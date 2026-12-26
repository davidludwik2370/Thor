package main
import "core:fmt"
import a "arith"
main :: proc() {
    n:=7
    fmt.println(double(a.plus(n)))
}
