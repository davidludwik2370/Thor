package main
import "core:fmt"
Kind :: enum {a,b}
main :: proc() {
    k:Kind=#switch {case true:.b
    case: foo}
    fmt.println(k)
}
