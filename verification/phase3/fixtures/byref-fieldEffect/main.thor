package main
import "core:fmt"
Record :: struct { n: int }
change :: proc(p: ^int) -> int { p^ = 9; return 3 }
main :: proc() {
    obj := Record{12}
    obj.n += change(&obj.n)
    fmt.println(obj.n)
}
