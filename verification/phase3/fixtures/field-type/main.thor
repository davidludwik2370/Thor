package main
import "core:fmt"
main :: proc() {
    name := "Liv"
    fmt.println(f"{name:q} {name: X} {true:T} {35:+05d} {1000:,d}")
    fmt.println(f`{{{name}}}`)
    fmt.println(f"")
}
