package main
import "core:fmt"
Key :: enum {one=1, two=one+1, four=two*2}
main :: proc() {
    fmt.println(Key.four, int(Key.two))
}
