package main
import "core:fmt"
A,B :: (#switch {case true:1,2
case: missing, missing})
main :: proc() {
    fmt.println(A,B)
}
