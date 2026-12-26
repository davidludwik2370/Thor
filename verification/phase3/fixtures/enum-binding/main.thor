package main
import "core:fmt"
Step :: enum u8 {zero, active=9, pending}
main :: proc() {
    x := Step.active
    y := Step.zero
    x,y = y,x
    fmt.println(x, y, int(y))
}
