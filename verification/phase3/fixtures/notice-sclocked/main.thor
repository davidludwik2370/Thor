package main
import "core:fmt"

main :: proc() {
    @(unused) x:=2
    { x:=3;x=4;fmt.println(x) }
    fmt.println(1)
}
