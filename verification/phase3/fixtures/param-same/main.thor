package main
import "core:fmt"
count :: proc($stride: int, value: int) -> int {
    if value <= 0 { return 0 }
    return 1 + count(stride, value - stride)
}
main :: proc() { fmt.println(count(2, 5)); fmt.println(count(3, 6)) }
