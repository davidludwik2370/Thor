package main
import "core:fmt"
Pair :: struct { left: string, right: string }
mark :: proc(value: string) -> string { fmt.println(value); return value }
main :: proc() {
    pair := Pair{right = mark("R"), left = mark("L")}
    fmt.println(pair)
}
