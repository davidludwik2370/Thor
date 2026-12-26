package main
import "core:fmt"
pick :: proc($N:int)->int { A,B :: #switch N {case 1: B+3,8
case: 0,1};return A+B }
main :: proc() {
    fmt.println(pick(1),pick(0))
}
