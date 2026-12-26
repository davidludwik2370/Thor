package main
import "core:fmt"

main :: proc() {
    R::struct{msg:string}
    s:="start"
    r:=R{msg=s}
    s="end"
    fmt.println(s,r.msg)
}
