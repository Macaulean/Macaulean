-- Dump the state after a real Core load: every symbol in Core.Dictionary (and
-- Core#"private dictionary"), with the class of its value. This is the oracle for
-- the M2Core load harness: "after loading Core, does symbol X exist and have a
-- value of class C?"
-- Run: M2 -q --no-preload --no-readline --silent dump_core_dictionary.m2   (DUMPOUT=<file>)
out = openOut getenv "DUMPOUT";
dumpDict = (tag, d) -> scan(sort keys d, k -> (
    s := d#k; v := value s; c := class v;
    out << tag << "\t" << k << "\t" << (if v === s then "unbound" else toString c) << "\n"));
dumpDict("exported", Core.Dictionary);
dumpDict("private", Core#"private dictionary");
out << close;
exit 0
