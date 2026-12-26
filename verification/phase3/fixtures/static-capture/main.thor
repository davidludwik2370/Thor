package main
import "core:fmt"
next :: proc(n:^int)->int{n^+=1;return 0}
main :: proc() {
    n:=0
    a:=[2]int{3,4}
    a[next(&n)] = switch n {case 1: 5
case:panic("wrong order")}
    fmt.println(a,n)
}
