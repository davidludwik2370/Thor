package main
import "core:fmt"
swap :: fn(x,y: int) -> int {
    a := x
    b := y
    a, b = b, a
    return a*10+b
}
main :: proc() {
    v := #run swap(2,3)
    fmt.println(v)
    fmt.println(#runtime swap(4,5))
}
