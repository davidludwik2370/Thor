package main
import "core:fmt"
classify :: fn(n: int) -> string {
    return switch n {
    case < 0: f"negative"
    case <= 10: f"low {n}"
    case: f"other {n}"
    }
}
A :: #run classify(20)
B :: #run classify(-1)
main :: proc() {
    fmt.println(A,B)
}
