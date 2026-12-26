package main
import "core:fmt"

main :: proc() {
    @(unused) helper :: proc()->int {return 0}
    fmt.println(2)
}
