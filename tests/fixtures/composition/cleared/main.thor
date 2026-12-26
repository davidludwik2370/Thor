package main
import "core:fmt"
main :: proc(){
    a ~:= make([dynamic]int)
    append(&a, 3)
    x := a[:]
    b := a
    a = nil
    append(&b,4)
    fmt.println(b[0])
    delete(b)
}
