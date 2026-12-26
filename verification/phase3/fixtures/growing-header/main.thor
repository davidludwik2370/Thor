package main
import "core:fmt"

main :: proc() {
    a ~:> make([dynamic]int, 1, 3)
    a[0] = 11
    v := a[:]
    v[0] += 3
    b := a
    append(&b, 8)
    fmt.println(a,b,v)
}
