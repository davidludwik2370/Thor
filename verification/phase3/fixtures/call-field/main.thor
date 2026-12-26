package main
import "core:fmt"
size :: proc(a: [2]int, scale: int = 2) -> int {
    return (a[0] + a[1]) * scale
}
main :: proc() { fmt.println(f"total: {size([1, 2])}") }
