package main
import "core:fmt"
change :: proc(a: []int) -> [2]int { a[1] = 8; return [4,5] }
compare :: proc(old: [2]int, dst: []int) -> bool { return old == change(dst) }
main :: proc() {
    a := [4,5]
    fmt.println(compare(a,a[:]), a)
}
