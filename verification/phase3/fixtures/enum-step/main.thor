package main
import "core:fmt"
Step :: enum u8 {zero, active=9, pending}
main :: proc() {
    v := Step.pending
    v += Step.active
    fmt.println(v, int(v))
}
