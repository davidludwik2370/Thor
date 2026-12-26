package main
import "core:fmt"

main :: proc() {
    @(unused) x:=1
    { x:=2;fmt.println(x) }
    fmt.println(3)
}
