package main
import "core:fmt"

main :: proc() {
    v :: 2
    if false { v :: 7
    fmt.println(v) } else { fmt.println(v)
    v :: 9 }
    fmt.println(v)
}
