package main
import "core:fmt"
Row :: struct { name: string }
main :: proc() {
    n := 4
    msg := f"record {n}"
    a := Row{msg}
    fmt.println(a.name)
    delete(msg)
}
