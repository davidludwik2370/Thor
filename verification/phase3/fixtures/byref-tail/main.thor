package main
import "core:fmt"
import "core:slice"
bump :: proc(p: ^int) { p^ += 2 }
cal :: fn(xs: []int) -> int { row ~:= slice.clone(xs[1:]); bump(&row[0]); return row[0] }
main :: proc() {
    xs := []int{3,4}
    fmt.println(cal(xs),xs)
}
