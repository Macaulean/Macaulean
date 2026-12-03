#!/usr/bin/env python3
"""Record what the installed Macaulay2 does to the file system and the process
table while it starts up.

The script runs `M2 <args>` under strace and reports:
  * every path the process probes or opens, its outcome (ok / ENOENT / ...),
    and a role (core / package / package-aux / doc / user / system / other);
  * for each regular file opened for reading: size and SHA-256. Together these
    files are the content a pure-mode virtual file system needs;
  * every subprocess it execs;
  * every file it opens for writing.

  fs_manifest.py --out <prefix> -- [M2 args...]

writes <prefix>.paths.tsv, <prefix>.files.tsv and <prefix>.summary.json.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

SYSCALL_RE = re.compile(
    r'^(?P<pid>\d+)\s+(?P<call>\w+)\((?P<args>.*)\)\s*=\s*(?P<ret>-?\d+|\?)\s*(?P<err>[A-Z]+)?')
UNFINISHED_RE = re.compile(r'^(?P<pid>\d+)\s+(?P<call>\w+)\((?P<args>.*)<unfinished \.\.\.>')
RESUMED_RE = re.compile(r'^(?P<pid>\d+)\s+<\.\.\. (?P<call>\w+) resumed>(?P<args>.*)\)\s*=\s*(?P<ret>-?\d+|\?)\s*(?P<err>[A-Z]+)?')
PATH_RE = re.compile(r'"((?:[^"\\]|\\.)*)"')

PATH_CALLS = {"openat", "open", "newfstatat", "stat", "lstat", "statx", "access",
              "faccessat", "faccessat2", "readlink", "readlinkat", "execve", "mkdir",
              "unlink", "unlinkat", "rename", "renameat", "renameat2", "chdir",
              "getdents64", "symlink", "link"}


def anonymize(path: str) -> str:
    """Replace the working and home directories, which are machine-specific."""
    cwd, home = os.getcwd(), os.environ.get("HOME", "")
    if path == cwd or path.startswith(cwd + "/"):
        return "<cwd>" + path[len(cwd):]
    if home and (path == home or path.startswith(home + "/")):
        return "<home>" + path[len(home):]
    return path


def role(path: str, share: str) -> str:
    if path.startswith(("/usr/lib", "/lib", "/proc/", "/sys/", "/etc/ld.so", "/dev/")) \
            or "/locale" in path or path.startswith("/usr/share/coreutils") \
            or "glibc-hwcaps" in path or re.search(r"\.so(\.[0-9.]+)?$", path) \
            or path.startswith("/usr/bin/../lib/") \
            or (path.rsplit("/", 1)[-1] in ("dirname", "sh") and not path.startswith("/usr/bin/")
                and not path.startswith("/bin/")):  # $PATH search by the /usr/bin/M2 wrapper
        return "system"
    if len(path) > 255 or "\\n" in path:
        return "not-a-path"  # e.g. fileExists applied to a documentation string
    if path.startswith(share + "Core/"):
        return "core"
    if path.startswith(share):
        rest = path[len(share):]
        if "/" not in rest:
            return "package" if rest.endswith(".m2") else "package-dir"
        return "package-aux"
    if "/share/doc/Macaulay2" in path or "/share/info" in path:
        return "doc"
    if path.startswith("<home>"):
        return "user"
    if path.startswith("<cwd>"):
        return "cwd"
    return "other"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--share", default="/usr/share/Macaulay2/")
    ap.add_argument("m2args", nargs=argparse.REMAINDER)
    a = ap.parse_args()
    args = [x for x in a.m2args if x != "--"]

    with tempfile.TemporaryDirectory() as td:
        log = Path(td) / "strace.txt"
        subprocess.run(["strace", "-f", "-qq", "-s", "512", "-e",
                        "trace=%file,%process,%desc", "-o", str(log), "M2", *args],
                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, timeout=600, check=False)
        lines = log.read_text(errors="replace").splitlines()

    pending: dict[tuple[str, str], str] = {}
    events = []  # (call, path, ok, err, flags)
    for line in lines:
        m = UNFINISHED_RE.match(line)
        if m:
            pending[(m.group("pid"), m.group("call"))] = m.group("args")
            continue
        m = RESUMED_RE.match(line)
        if m:
            args_s = pending.pop((m.group("pid"), m.group("call")), "") + m.group("args")
            call, ret, err = m.group("call"), m.group("ret"), m.group("err")
        else:
            m = SYSCALL_RE.match(line)
            if not m:
                continue
            call, args_s, ret, err = m.group("call"), m.group("args"), m.group("ret"), m.group("err")
        if call not in PATH_CALLS:
            continue
        paths = PATH_RE.findall(args_s)
        if not paths:
            continue
        path = anonymize(paths[0])
        if call == "execve":
            events.append(("execve", path, ret != "-1", err, " ".join(PATH_RE.findall(args_s)[1:])))
            continue
        flags = ""
        if call in ("openat", "open"):
            flags = "write" if re.search(r"O_WRONLY|O_RDWR|O_CREAT", args_s) else "read"
            if "O_DIRECTORY" in args_s:
                flags = "dir"
        events.append((call, path, ret not in ("-1",), err, flags))

    # Aggregate per (path, call, outcome).
    agg = Counter()
    for call, path, ok, err, flags in events:
        agg[(path, call, "ok" if ok else (err or "fail"), flags)] += 1

    rows = []
    for (path, call, outcome, flags), n in sorted(agg.items()):
        rows.append((role(path, a.share), path, call, outcome, flags, n))

    a.out.parent.mkdir(parents=True, exist_ok=True)
    with open(f"{a.out}.paths.tsv", "w") as f:
        f.write("role\tpath\tsyscall\toutcome\tflags\tcount\n")
        for r in rows:
            if r[0] == "system":
                continue
            if r[0] == "not-a-path":
                r = (r[0], r[1][:60] + "...", *r[2:])
            f.write("\t".join(map(str, r)) + "\n")

    # Files read successfully: these are the VFS contents.
    read_files = sorted({p for c, p, ok, e, fl in events
                         if c in ("openat", "open") and ok and fl == "read"
                         and role(p, a.share) not in ("system", "cwd", "user") and os.path.isfile(p)})
    with open(f"{a.out}.files.tsv", "w") as f:
        f.write("role\tpath\tbytes\tsha256\n")
        tot = defaultdict(lambda: [0, 0])
        for p in read_files:
            data = Path(p).read_bytes()
            r = role(p, a.share)
            tot[r][0] += 1
            tot[r][1] += len(data)
            f.write(f"{r}\t{p}\t{len(data)}\t{hashlib.sha256(data).hexdigest()}\n")

    probes = Counter()
    neg = Counter()
    for (path, call, outcome, flags), n in agg.items():
        r = role(path, a.share)
        if r == "system":
            continue
        probes[call] += n
        if outcome != "ok":
            neg[(r, outcome)] += n
    summary = {
        "m2_args": args,
        "m2_version": subprocess.run(["M2", "--version"], capture_output=True, text=True).stdout.strip(),
        "files_read_by_role": {r: {"files": v[0], "bytes": v[1]} for r, v in sorted(tot.items())},
        "distinct_nonsystem_paths": len({r[1] for r in rows if r[0] != "system"}),
        "nonsystem_syscalls": dict(probes.most_common()),
        "failed_probes_by_role": {f"{r}:{o}": n for (r, o), n in sorted(neg.items())},
        "subprocesses": [{"path": p, "argv": fl} for c, p, ok, e, fl in events
                         if c == "execve"],
        "files_opened_for_write": sorted({p for c, p, ok, e, fl in events
                                          if c in ("openat", "open") and fl == "write"
                                          and role(p, a.share) != "system"}),
        "packages_loaded": sorted({Path(p).stem for p in read_files
                                   if role(p, a.share) == "package"}),
    }
    Path(f"{a.out}.summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    json.dump(summary, sys.stdout, indent=1)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
