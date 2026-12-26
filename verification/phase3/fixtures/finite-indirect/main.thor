package main
import "core:fmt"
change :: proc(a: []int) -> [3]int { a[1] = 8; return [4,5,6] }
compare :: proc(old: [3]int, dst: []int) -> bool { return old == change(dst) }
main :: proc() {
    a := [4,5,6]
    fmt.println(compare(a,a[:]), a)
}
