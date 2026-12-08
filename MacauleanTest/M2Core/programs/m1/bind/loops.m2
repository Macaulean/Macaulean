-- `for` opens a scope for the variable, `when`, `list` and `do`, but not `in`,
-- `from` or `to`
f = n -> for i from n to n + 1 do (j := i; k = j)
g = i -> for i in i when i < 1 list i do (i, n := i)
h = () -> (for i to 3 list for j to i list (i, j))
-- no other construct opens a scope
m = () -> (while (a := 0) < 1 do (b := 1); new T from (c := 2); (a, b, c))
