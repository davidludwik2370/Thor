package main
import "core:fmt"

main :: proc() {
    a := i32(-5)
    a*=2
    fmt.println(a)
}
