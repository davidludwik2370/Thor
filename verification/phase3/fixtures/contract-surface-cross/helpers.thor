package main

@(contract={.write(xs)})
put :: proc(xs: []int, x: int) { xs[0] = x }
@(contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }
