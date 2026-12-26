package main
import "core:fmt"

main :: proc() {
    a:=3
    b:=4
    a,b = #switch {case true:b,a
case:break}
    fmt.println(a,b)
}
