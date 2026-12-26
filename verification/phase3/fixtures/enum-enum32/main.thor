package main
import "core:fmt"
E :: enum i32 { one, two, three, }
main :: proc() {
    a:E = .two
    fmt.println(a)
}
