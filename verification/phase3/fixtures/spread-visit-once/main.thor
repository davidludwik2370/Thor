package main
import "core:fmt"

keep :: proc(i: int) -> bool { fmt.println(i); return i != 1 }
get :: proc(xs: []int, i: int) -> []int { fmt.println(i+10); return xs }

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    a ~:= [..get(row, i) for row, i in rows if keep(i)]
    fmt.println(a)
}
