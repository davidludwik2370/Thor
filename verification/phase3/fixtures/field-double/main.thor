package main
import "core:fmt"
twice :: proc(n: int, inc: int = 2) -> int { return n*inc }
main :: proc() {
    data := [3, 4]
    fmt.println(f"{twice(data[-1]):04d}")
    fmt.println(f"{twice(inc=3,n=data[0])}")
}
