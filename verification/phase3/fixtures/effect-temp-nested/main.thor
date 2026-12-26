package main
import "core:fmt"

main :: proc() {
    for i in 0..<3 { defer delete(make([]int,i)) }
    fmt.println(4)
}
