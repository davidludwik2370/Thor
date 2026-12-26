package main
import "core:fmt"

main :: proc() {
    s:=f"kept {7}"
    flag:=false
    _,n:=switch {case true:(flag ? f"other {2}" : s),6
    case:f"no {1}",7}
    fmt.println(n,s)
    delete(s)
}
