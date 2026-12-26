package main
import "core:fmt"
yes :: proc(p:^int) -> bool {p^+=1;return true}
main :: proc() {
    n:=0
    v := int(yes(&n))
    fmt.println(v,n)
}
