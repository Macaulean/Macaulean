-- Count calls to compiled builtins during a real Macaulay2 Core load.
--
-- Run it with `M2 --no-core` (see trace_startup.sh). Builtins are protected and
-- cannot be rebound, so this script shadows them instead: it creates a new
-- dictionary at the front of dictionaryPath and binds each name there to a
-- counting wrapper around the original function. Then it loads Core the normal
-- way, through startup's `loadCore path`. Every name Core resolves at parse time
-- binds to a wrapper.
--
-- The Core load proceeds through the whole loadsequence. It then stops at
-- exports.m2, which expects the builtins to be in Core's own dictionary, not in
-- the shadow. So the counts cover startup.m2's call to Core.m2 up to (not
-- including) exports.m2. They do not include calls startup.m2 makes before Core
-- is loaded.
--
-- Environment:
--   TRACEOUT   output TSV path (name<TAB>count), required
--   TRACEPAT   regex selecting names to wrap (default "^raw")
--   TRACEEXCL  comma-separated names not to wrap. Core erases or
--              identity-compares some builtins, so these cannot be traced;
--              see trace_startup.sh.
pat := if getenv "TRACEPAT" == "" then "^raw" else getenv "TRACEPAT";
excl := new MutableHashTable;
scan(separate(",", getenv "TRACEEXCL"), k -> excl#k = true);
calls := new MutableHashTable;
orig := first dictionaryPath;
shadow := new GlobalDictionary;
names := select(keys orig, k -> match(pat, k) and not excl#?k);
wrapped := 0;
scan(names, k -> (
  f := value getGlobalSymbol(orig, k);
  if instance(f, CompiledFunction) then (
    s := getGlobalSymbol(shadow, k);
    s <- (x -> (calls#k = (if calls#?k then calls#k else 0) + 1; f x));
    wrapped = wrapped + 1)));
stderr << "wrapped " << wrapped << endl;
dictionaryPath = prepend(shadow, dictionaryPath);
dump := () -> (
  out := openOut getenv "TRACEOUT";
  scan(names, k -> out << k << "\t" << (if calls#?k then calls#k else 0) << "\n");
  out << close;
  exit 0);
-- This must be a single statement. After Core has rearranged the dictionaries,
-- any later statement in this file would no longer parse.
(try loadCore path else stderr << "loadCore raised an error (expected at exports.m2)" << endl; dump())
