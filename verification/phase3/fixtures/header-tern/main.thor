package main
import "core:fmt"

main :: proc() {
    s:=f"kept {7}"
    flag:=true
    _,n:=(f"other {2}" if flag else s),6
    fmt.println(n,s)
    delete(s)
}
