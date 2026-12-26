package main
import "core:fmt"
next :: proc(n:^int)->int {n^+=1;return 0}
main :: proc() {
    n:=0
    a:=[2]int{1,2}
    a[next(&n)] = #switch {case true: break
    case:8}
    fmt.println(a,n)
}
