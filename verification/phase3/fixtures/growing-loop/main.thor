package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int)
    for i in 0..<3 { append(&a, i*i) }
    for v, i in a { fmt.println(v,i) }
    b ~:= [x+1 for x in a]
    fmt.println(b)
}
