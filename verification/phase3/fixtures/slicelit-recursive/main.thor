package main
import "core:fmt"
walk :: proc(n: int) {
    table :> []int{4, 10, 70}
    defer fmt.println(table[n])
    if n > 0 { walk(n-1) }
}
main :: proc() { walk(2) }
