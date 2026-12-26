package main
import "core:fmt"
import t "core:time"

Span :: t.Duration
Age :: distinct i64
main :: proc() {
    d := Span(5)
    fmt.println(scale(d), type_of(scale(d)) == t.Duration, keep(Age(2)))
}
