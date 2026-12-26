package main
import "core:fmt"
next :: proc(n:^int)->int {n^+=1;return n^-1}
main :: proc() {
    a:=[2]int{1,2}
    n:=0
    a[next(&n)],a[next(&n)] = #switch {case false:break
case:8,9}
    fmt.println(a,n)
}
