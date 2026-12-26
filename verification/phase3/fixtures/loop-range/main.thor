package main
import "core:fmt"

sum :: proc(start: int, stop: int) -> int {
    acc := 0
    for i in start..<stop { acc += i }
    return acc
}
main :: proc() { fmt.println(sum(1, 5)) }
