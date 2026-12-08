-- `:=` inside a function is local, `=` assigns what is visible
f = () -> (a := 1; b = 2; (a, b))
g = () -> (a := a; a)
h = x -> (x := x + 1; x)
k = () -> (if true then (c := 1); c)
m = () -> (y := 1; () -> (y = 2; z := y; () -> (y, z)))
n = () -> (try (d := 1) else (e := 2); while false do (w := 3); (d, e, w))
