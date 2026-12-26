package main
import "core:fmt"

main :: proc() {
    x:=3
    for x in 1..<x { fmt.println(x) }
    fmt.println(x)
}
