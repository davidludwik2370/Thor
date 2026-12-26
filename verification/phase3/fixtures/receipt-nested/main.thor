package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> Box { return Box{f"id {i}"} }
Envelope :: struct { data: Box, id: int }
make_one :: fn(n: int) -> Envelope { return {wrap(n), n} }
main :: proc() {
    e := make_one(7)
    defer delete(e.data.label)
    fmt.println(e)
}
