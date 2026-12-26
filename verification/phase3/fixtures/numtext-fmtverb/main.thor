package main
import "core:fmt"
main :: proc() {
    a := Integer(255)
    defer delete(a)
    fmt.println(f"{a:#x} {a:#X} {a:#b} {a:#o} {a:#z} {a:+08i}")
    fmt.println(f"{a:+010,d} {a:010,.7d} {a:#08X} {-a:#08x}")
    fmt.println(f"|{a:+08s}|{a:08T}|{a:+08w}|{a:08.5s}|")
}
