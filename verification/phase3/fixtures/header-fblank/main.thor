package main
import "core:fmt"

main :: proc() {
    n:=0
    _,n=switch{case true:f"other {4}",5
    case:break}
    fmt.println(n)
}
