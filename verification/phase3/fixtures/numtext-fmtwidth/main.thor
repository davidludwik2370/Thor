package main
import "core:fmt"
item :: proc(n: int) -> Integer { fmt.println(n); return Integer(n) }
width :: proc() -> int { fmt.println(7); return 7 }
main :: proc() {
    text := f"{item(8):0{width()}d}|{item(9):{width()}d}"
    defer delete(text)
    fmt.println(text)
}
