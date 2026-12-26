package main
import "core:fmt"
N :: distinct u8
main :: proc() {
    n:=N(255)
    n+=2
    fmt.println(n)
}
