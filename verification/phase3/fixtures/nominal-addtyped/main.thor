package main
import "core:fmt"
D :: distinct u8
main :: proc() {
    v:=D(255)
    fmt.println(v+1)
}
