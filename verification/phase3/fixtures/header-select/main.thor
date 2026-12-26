package main
import "core:fmt"

main :: proc() {
    s:=f"kept {7}"
    flag:=false
    _,n:= (flag ? f"other {2}" : s),6
    fmt.println(n,s)
    delete(s)
}
