package main
import "core:fmt"
observe :: proc(v: int) -> int { fmt.println(v); return v }
main :: proc() {
    switch observe(3) {
    case observe(4)..<observe(6): fmt.println(10)
    case observe(2)..=observe(3): fmt.println(20)
    case: fmt.println(30)
    }
    choice := switch observe(2) {
        case: observe(77)
        case 0: observe(88)
        case >= 2: observe(99)
    }
    fmt.println(choice)
}
