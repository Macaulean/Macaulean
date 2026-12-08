#!/usr/bin/env python3
"""Check m2core-parse failures against a real Macaulay2.

For every failing file of a `m2core-parse --json` report, run M2 on the text from
the start of the failing statement onwards. M2 parses a whole statement before
evaluating anything, so it must report the same error at the same place.

usage: check_parse_errors.py REPORT.json M2_SRC [--m2 M2]
"""
import argparse, json, os, re, subprocess, sys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("report")
    ap.add_argument("m2_src")
    ap.add_argument("--m2", default="M2")
    ap.add_argument("--work", default=os.path.join(os.path.dirname(__file__), "..", "..",
                                                   ".lake", "m2core-check"))
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    reports = json.load(open(args.report))
    if isinstance(reports, dict):
        reports = [reports]
    agree = disagree = 0
    for report in reports:
        for f in report["files"]:
            err = f.get("first_error")
            # bind errors are checked by diff_binding.py: M2 would have to
            # evaluate the earlier statements to reach them
            if not err or err.get("class") == "bind":
                continue
            data = open(os.path.join(args.m2_src, f["path"]), "rb").read()
            lines = data.split(b"\n")
            first = err.get("statement_line", err["line"])
            # keep line numbers' offset known and columns unchanged: blank out
            # what precedes the statement on its first line
            head = lines[first - 1]
            col = err.get("statement_col", 0)
            lines[first - 1] = b" " * col + head[col:] if b"\t" not in head[:col] else head
            snippet = b"\n".join(lines[first - 1:])
            path = os.path.join(args.work, "snippet.m2")
            open(path, "wb").write(snippet)
            run = subprocess.run([args.m2, "--script", path], stdin=subprocess.DEVNULL,
                                 capture_output=True, timeout=120)
            output = (run.stdout + run.stderr).decode("utf-8", "replace")
            m = re.search(r"snippet\.m2:(\d+):(\d+)(?:-\d+:\d+)?:\(\d+\)(?::\[\d+\])?: error: (.*)",
                          output)
            ours = (err["line"], err["col"], err["message"])
            theirs = (int(m.group(1)) + first - 1, int(m.group(2)), m.group(3)) if m else None
            if theirs == ours:
                agree += 1
                print(f"agree    {f['path']}:{ours[0]}:{ours[1]}: {ours[2]}")
            else:
                disagree += 1
                shown = theirs if theirs else output.strip().splitlines()[:3]
                print(f"DISAGREE {f['path']}\n  ours: {ours}\n  M2:   {shown}")
    print(f"{agree} agree, {disagree} disagree")
    return 1 if disagree else 0


if __name__ == "__main__":
    sys.exit(main())
