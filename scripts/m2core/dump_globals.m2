-- Dump the global namespace of `M2 --no-core`: what the D layer and startup.m2
-- define before Core.m2 runs. One line per symbol:
--   name<TAB>class of value<TAB>protected? (tested by reassigning the same value)
-- Run: M2 --no-core -q --no-readline --silent dump_globals.m2 </dev/null  (DUMPOUT=<file>)
(
  out := openOut getenv "DUMPOUT";
  d := first dictionaryPath;
  scan(keys d, k -> (
    s := getGlobalSymbol(d, k);
    v := value s;
    c := class v;
    cn := if c === Symbol and v === s then "unbound" else (
      ks := select(keys d, j -> value getGlobalSymbol(d, j) === c);
      if #ks > 0 then first ks else simpleToString c);
    out << k << "\t" << cn << "\t" << (try (s <- v; "") else "protected") << "\n"));
  out << close;
  exit 0)
