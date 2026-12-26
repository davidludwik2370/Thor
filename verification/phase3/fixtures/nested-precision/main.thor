package main
import "core:fmt"
toWord :: proc(x:f32) -> int {return int(x)}
main :: proc() {
    fmt.println(toWord(-4.75),toWord(7.9375))
}
