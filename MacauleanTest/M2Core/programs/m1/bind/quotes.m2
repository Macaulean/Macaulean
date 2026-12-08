-- symbol, local, global and threadLocal
a := 1
f = () -> (symbol a, global a, symbol b, local c, local c, c, symbol c)
g = () -> (x := 1; () -> (symbol x, local x, x))
h = () -> (threadLocal t; t = 1; (t, symbol t))
symbol if
symbol (*)
local a
local d
d
