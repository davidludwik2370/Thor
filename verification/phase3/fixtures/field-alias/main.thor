package main
import "core:fmt"
use :: proc(value: string) {
    fmt.println(len(value))
    fmt.println(f"input {value:q}")
    fmt.println(value == "42")
}
main :: proc() {
    data := f"{6*7}"
    defer delete(data)
    alias := data
    defer fmt.println(alias)
    use(alias)
}
