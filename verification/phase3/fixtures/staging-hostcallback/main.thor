package main
import "core:fmt"
twice :: fn(x: int) -> int { 2*x }
pick :: fn(f: fn(x: int)->int, x: int) -> int { f(x) }
main :: proc() {
    a := #run pick(twice, 21)
    fmt.println(a)
}
