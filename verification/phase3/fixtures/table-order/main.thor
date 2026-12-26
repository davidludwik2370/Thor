package main
import "core:fmt"
mark :: proc(v: int) -> int { fmt.println(v); return v }
main :: proc() {
    data := [4, 2, 4, 1]
    lookup ~:= map[int]int{mark(k)=mark(i + 10) for k, i in data if k != 2}
    fmt.println(len(lookup), lookup[4], lookup[2], 1 in lookup, 2 in lookup)
}
