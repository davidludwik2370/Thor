package main
import "core:fmt"

main :: proc() {
    a:=set[int]{1,2}
    b:=a
    _,n:=b,4
    fmt.println(n,1 in a)
    delete(a)
}
