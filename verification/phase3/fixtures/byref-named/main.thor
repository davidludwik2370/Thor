package main
import "core:fmt"
next :: proc(a: int) -> int { fmt.println(a); return a }
form :: proc(first: int, xs: []int, last: int) -> int { return first*100+xs[0]*10+last }
main :: proc() {
    v := form(last=next(4),xs=[]int{next(2), next(3)},first=next(1))
    fmt.println(v)
}
