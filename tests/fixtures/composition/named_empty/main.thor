package main
import "core:fmt"
parts :: proc(count: int) {
    Total :: 12
    rows ~:> [Total / count for _ in 0..<count]
    fmt.println(rows)
}
main :: proc() {
    parts(3)
    parts(0)
}
