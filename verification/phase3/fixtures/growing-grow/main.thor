package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int)
    for i in 0..<9 { append(&a, i) }
    fmt.println(a, cap(a), a[-1], a[2:4])
}
