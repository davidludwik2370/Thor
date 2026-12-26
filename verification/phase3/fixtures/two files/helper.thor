package main

quad :: proc(x: int) -> int {
    a :> 2 * x
    b : int = a + a
    return b
}
