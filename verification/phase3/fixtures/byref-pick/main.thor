package main
import "core:fmt"
first :: proc(x: ^int, y: ^int) { x^,y^ = 7,8 }
main :: proc() {
    a := 3
    first(&a,&a)
    fmt.println(a)
}
