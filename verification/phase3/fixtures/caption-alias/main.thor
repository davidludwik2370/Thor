package main
import "core:fmt"
Caption :: string
Row :: struct { caption: Caption, age: int }
main :: proc() {
    v := Row{"π", 9}
    fmt.println(v)
    fmt.println(v.caption == "π", len(v.caption))
}
