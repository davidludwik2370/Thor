package main
import "core:fmt"

main :: proc() {
    k:=set[int]{4,5}
    _,n:=switch {case true:k,3
    case:set[int]{7},8}
    fmt.println(n,len(k))
    delete(k)
}
