package main
import "core:fmt"

main :: proc() {
    k :: 2
    { fmt.println(k)
    k :: 8 }
    fmt.println(k)
}
