package main
import "core:fmt"
Step :: enum u8 {zero, active=9, pending}
main :: proc() {
    s := Step(9)
    fmt.println(s, type_of(s)==Step, int(Step.pending))
}
