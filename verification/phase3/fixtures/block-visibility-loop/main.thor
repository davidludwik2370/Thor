package main
import "core:fmt"

main :: proc() {
    n :: 3
    for i in 0..<2 { fmt.println(n+i)
    n :: 7 }
    fmt.println(n)
}
