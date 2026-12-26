package main
import "core:fmt"
Alias :: int
Ticket :: distinct int
numeric :: proc(x: $T) -> int where T in [int, f32, f64] {
    return 1
}
other :: proc(x: $T) -> int where T not_in [int, f32, f64] {
    return 2
}
pick :: proc{numeric,other}
main :: proc() {
    a := Alias(6)
    b := Ticket(3)
    fmt.println(pick(a),pick(b))
}
