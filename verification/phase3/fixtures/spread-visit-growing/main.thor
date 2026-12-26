package main
import "core:fmt"

main :: proc() {
    row ~:= [dynamic]int{i for i in 3..<5}
    a ~:= [..row for _ in 0..<2]
    fmt.println(a)
}
