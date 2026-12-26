package main
import "core:fmt"

main :: proc() {
    a,b:=2,"before"
    a,b=switch a {case 1: 3,"after"
    case:break}
    fmt.println(a,b)
}
