package main
import "core:fmt"

main :: proc() {
    x:=8
    { @(unused) x:=3 }
    fmt.println(x)
}
