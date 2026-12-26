package main
import "core:fmt"

main :: proc() {
    n:=1
    _,n=switch n {case 2:set[int]{5},1
    case:break}
    fmt.println(n)
}
