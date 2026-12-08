-- `except` opens a scope for its variable and `do` clause only
f = () -> (try (a := 1) except e do (b := e; a))
g = () -> (try 1 then (c := 2) except e do (e, c))
