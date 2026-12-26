package main
import "core:fmt"
swap :: proc(a,b: ^int) { a^,b^ = b^,a^ }
main :: proc() {
    x := 2
    y := 3
    swap(&x, &y)
    fmt.println(x,y)
}
