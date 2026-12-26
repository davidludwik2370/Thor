package main
import "core:fmt"
Envelope :: struct { label: string }
main :: proc() {
    x := Envelope{"one\ntwo"}
    fmt.println(x)
    fmt.println(len(x.label))
}
