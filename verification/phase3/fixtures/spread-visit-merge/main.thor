package main
import "core:fmt"

main :: proc() {
    a ~:= map[int]int{i=i+5 for i in 1..<3}
    b ~:= map[int]int{i=i+8 for i in 2..<4}
    merged ~:= map[int]int{..(i == 0 ? a : b) for i in 0..<2}
    fmt.println(merged[2])
    fmt.println(len(merged))
}
