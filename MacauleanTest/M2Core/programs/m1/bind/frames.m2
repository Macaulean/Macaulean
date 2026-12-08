-- a function without parameters or locals has no frame and is not counted
x -> () -> () -> x
x -> () -> (y := 1; () -> (x, y))
-- the middle frame gets its slot after `x` is bound: depth 1 all the same
x -> () -> ((() -> x); z := 1)
