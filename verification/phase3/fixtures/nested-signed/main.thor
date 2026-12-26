package main
import "core:fmt"
toWord :: proc(x:f64) -> int {return int(x)}
main :: proc() {
    fmt.println(toWord(-3.875),toWord(4.5),toWord(-0.9),toWord(0))
}
