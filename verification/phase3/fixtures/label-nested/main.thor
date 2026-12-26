package main
import "core:fmt"
classify :: fn(n: int) -> string {
    return switch n {
    case < 0: f"negative"
    case <= 10: n == 2 ? f"pair" : f"low {n}"
    case: f"other {n}"
    }
}
main :: proc() {
    for n in [-1, 2, 20] {
        x ~:> classify(n)
        fmt.println(n, x)
    }
}
