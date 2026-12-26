package main
import "core:fmt"

classify :: fn(input: int) -> int {
    switch input {
    case <= -1: -4
    case > 8: 1
    case >= 5: 2
    case != 0: 3
    case: 0
    }
}

main :: proc() {
    n := 6
    fmt.println(classify(n))
}
