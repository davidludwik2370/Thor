package main
import "core:fmt"

main :: proc() {
    v :: 3
    switch v { case 3: fmt.println(v)
    v :: 2
    case: fmt.println(v) }
    fmt.println(v)
}
