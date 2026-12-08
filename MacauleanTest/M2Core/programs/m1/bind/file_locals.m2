-- `:=` at top level makes a variable of the file's frame; `=` a global
a := 1;
b = 2
f = () -> (a, b)
g = () -> () -> a = 3
h = x -> (x, a)
a := a + 1
f
