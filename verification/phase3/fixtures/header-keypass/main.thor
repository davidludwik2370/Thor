package main
import "core:fmt"

main :: proc() {
    k:=set[int]{4,5}
    flag:=false
    _,n:=(flag ? set[int]{7} : k), 3
    fmt.println(n,len(k))
    delete(k)
}
