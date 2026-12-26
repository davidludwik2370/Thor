package main
import "core:fmt"

main :: proc() {
    @(unused) x:=3
    when false {fmt.println(x)}
    fmt.println("ok")
}
