package main
import "core:fmt"
Step :: enum u8 {zero, active=9, pending}
main :: proc() {
    s := Step(3)
    fmt.println(s, int(s))
}
