x -> x
() -> 1
(x,y) -> x+y
x -> y -> x+y
f = x -> x, 1
f = x -> (y := x; z = y; z)
for i from 1 to 3 do (s := i)
s := 0
make = () -> (n := 0; () -> (n = n+1; n))
(a,b) = (b,a)
(a,b) := c
f x := x
f(ZZ, ZZ) := (a,b) -> a
- Matrix := m -> m
Ring _* := f
T ! := f
MutableMatrix _ Sequence := (M, ij) -> M
new Set from List := Set => (S,x) -> x
a#b = c
a.b = c
a_(0,1) = 2
x -> return x
