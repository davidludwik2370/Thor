package main
import "core:fmt"

main :: proc() {
    X :: A+B
    A,B :: #switch V {case 1: B+1,8
case:1,2}
    V :: 1
    fmt.println(X,A,B)
}
