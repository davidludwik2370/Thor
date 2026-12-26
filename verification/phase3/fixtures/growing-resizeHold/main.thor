package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int,1,4)
    b := a
    a[0] = 9
    clear(&a)
    fmt.println(len(a),len(b),b)
    resize(&a, 1)
    fmt.println(a,b)
}
