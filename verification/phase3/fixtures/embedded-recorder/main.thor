package main
import "core:fmt"
Pair :: struct { a: Integer, b: Integer }
emit :: proc(n: int) -> Integer { fmt.println(n); return Integer(n) }
main :: proc() {
    p := Pair{b=emit(30), a=emit(12)}
    fmt.println(p.a == 12, p.b == 30)
    delete(p.a)
    delete(p.b)
}
