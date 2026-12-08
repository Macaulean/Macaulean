#!/bin/sh
# Measure which compiled builtins the installed Macaulay2 calls while it loads Core.
#
#   scripts/m2core/trace_startup.sh raw <out.tsv>   # only raw* builtins
#   scripts/m2core/trace_startup.sh all <out.tsv>   # every compiled builtin
#
# Writes name<TAB>count. See trace_startup.m2 for the method and its limits.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mode=${1:?mode: raw|all}
out=${2:?output tsv}
case "$mode" in
  raw) pat='^raw' ;;
  all) pat='.' ;;
  *) echo "mode must be raw or all" >&2; exit 2 ;;
esac
# These cannot be wrapped.
#  * Core erases the symbol and redefines it: denominator, exit, flatten, numerator.
#  * The math functions: typicalvalues.m2 turns them into methods via
#    globalAssign(baseName k, ...). A wrapper has no base name, so wrapping them
#    makes Core fail with "baseName: no base name available". The list was found
#    by bisection against M2 1.25.11.
excl="denominator,exit,flatten,numerator,inverseErf,log1p,agm,erf,eint,acos,cos,cot,csc,Beta,exp,Digamma,erfc,inverseRegularizedGamma,log,Gamma,regularizedGamma,expm1,sec,atan2,csch,asin,sin,tanh,sqrt,inverseRegularizedBeta,sech,sinh,zeta,regularizedBeta,atan,tan,cosh,coth"
TRACEPAT="$pat" TRACEEXCL="$excl" TRACEOUT="$(realpath -m "$out")" \
  M2 --no-core -q --no-readline --silent "$here/trace_startup.m2" </dev/null
echo "$excl"
