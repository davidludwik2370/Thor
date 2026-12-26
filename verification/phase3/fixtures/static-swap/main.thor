package main
import "core:fmt"

main :: proc() {
    a,b:=1,2
    a,b=#switch {case true:b,a
    case: missing}
    fmt.println(a,b)
}
