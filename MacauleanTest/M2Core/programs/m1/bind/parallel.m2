-- any bracket on the left of `=` or `:=` assigns in parallel
(a, b) = (1, 2)
f = () -> ((a, c) := (1, 2); {a, d} = (c, a); [e] := 1; <|g, h|> := 2; (e, g, h))
-- newer than 1.25.11: other targets, an empty item, and `() =`
k = x -> ((x#0, x.y, (p, q)) := x; (, r) := x; (a, , s) = x; () = x; (r, s))
