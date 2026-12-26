package main
import "core:fmt"

@(unused) old :: 11
@(unused) dormant :: proc() {fmt.println(1)}
main :: proc() {
    fmt.println(8)
}
