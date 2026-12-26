package main
import "core:fmt"

inside :: proc($N: int, x: int) -> bool where N in 1..=3 {
    keys ~:= set[int]{i for i in 0..<N}
    return x in 0..<N && x in keys
}
main :: proc() {
    fmt.println(inside(3, 2), inside(3, 3))
}
