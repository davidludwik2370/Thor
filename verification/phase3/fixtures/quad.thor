package main

quad :: proc(x: int) -> int {
    a :> 2 * x
    b : int = a + a
    return b
}

main :: proc() {
    if quad(3) != 12 { panic("quad") }
}
