package main
import "core:fmt"
tap :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    fmt.println(f"{{{tap(11):0{tap(4)}d}}} {tap(20):#x} {true}!")
    fmt.println(f"{tap(5)}-{tap(6)}")
}
