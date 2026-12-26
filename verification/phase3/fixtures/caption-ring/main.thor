package main
import "core:fmt"
Entry :: struct { title: string, n: int }
make_entry :: proc(i: int) -> Entry { if i == 1 { return Entry{"one",i} }; return Entry{"two",i} }
main :: proc() {
    for i in 1..=3 { fmt.println(make_entry(i)) }
}
