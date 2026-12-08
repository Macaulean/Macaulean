#!/bin/sh
# Regenerate the M2Core prep catalogs in docs/m2core.
#
#   scripts/m2core/regen.sh <path to M2 repo>/M2/Macaulay2 [--measure]
#
# --measure also reruns the measurements against the installed M2 binary
# (startup trace, global and Core dictionary dumps, file-system manifests). Without it, the committed data files
# are reused.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
src=${1:?path to M2/Macaulay2 source}
data="$root/docs/m2core/data"
ver=$(M2 --version 2>/dev/null || echo unknown)
trace="$data/startup-builtin-calls-M2-$ver.tsv"
globals="$data/nocore-globals-M2-$ver.tsv"
if [ "${2:-}" = "--measure" ]; then
  "$here/trace_startup.sh" all "$trace" > "$data/startup-trace-excluded.txt"
  DUMPOUT="$globals" M2 --no-core -q --no-readline --silent "$here/dump_globals.m2" </dev/null
  LC_ALL=C sort -o "$globals" "$globals"
  DUMPOUT="$data/core-dictionary-M2-$ver.tsv" \
    M2 -q --no-preload --no-readline --silent "$here/dump_core_dictionary.m2" </dev/null
  fs="$data/fs"
  python3 -I "$here/fs_manifest.py" --out "$fs/startup-nopreload" -- \
    -q --no-readline --silent --no-preload -e 'exit 0' >/dev/null
  python3 -I "$here/fs_manifest.py" --out "$fs/startup-default" -- \
    -q --no-readline --silent -e 'exit 0' >/dev/null
  python3 -I "$here/fs_manifest.py" --out "$fs/needsPackage-Saturation-nopreload" -- \
    -q --no-readline --silent --no-preload -e 'needsPackage "Saturation"; exit 0' >/dev/null
fi
python3 -I "$here/scrape_d.py" --m2 "$src" --out "$root/docs/m2core" \
  --trace "$trace" --trace-excluded "$data/startup-trace-excluded.txt" \
  --globals "$globals" --binary-version "$ver"
# the boot dictionary of the binder, Macaulean/M2Core/BootNames.lean
python3 -I "$here/gen_boot.py" "$src"
