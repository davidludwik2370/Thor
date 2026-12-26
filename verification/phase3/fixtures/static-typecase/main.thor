package main
import "core:fmt"
A,B :: #switch {case true: 4,5
case: false,true}
main :: proc() {
    x:i8=A
    y:u16=B
    fmt.println(x,y)
}
