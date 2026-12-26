package main
import "core:fmt"

main :: proc() {
    for i in 0..<4 {
        a ~:= make([dynamic]int)
        defer fmt.println(a)
        append(&a, i)
        if i == 1 { continue }
        if i == 2 { break }
        append(&a, 10)
    }
}
