package main
import "core:fmt"
Envelope :: struct { label: string }
width :: fn(x: Envelope) -> int { len(x.label) }
main :: proc() {
    x := Envelope{"hello"}
    fmt.println(width(x))
}
