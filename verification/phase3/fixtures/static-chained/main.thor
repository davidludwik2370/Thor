package main
import "core:fmt"
A,B :: #switch N {case 2: 7,9
case:missing}
N,M :: #switch {case true:M-1,3
case:0,0}
main :: proc() {
    fmt.println(A,B,N,M)
}
