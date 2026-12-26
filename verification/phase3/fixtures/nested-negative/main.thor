package main
import "core:fmt"
toWord :: proc(x:f64) -> int {return int(x)}
main :: proc() {
    fmt.println(toWord(-9223372036854775808.0),toWord(9223372036854774784.0))
}
