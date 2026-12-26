package main
import "core:fmt"
square :: fn(x:int) -> int { x*x }
main :: proc() {
    a := #run square(square(2))
    fmt.println(a)
}
