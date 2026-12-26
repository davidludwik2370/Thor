package main
import "core:fmt"
Row :: struct { count: int, items: []int }
main :: proc() {
 a :> [3]int{2,3,4}
 cp := Row{items=a[1:]}
 cp.count = 7
 fmt.println(cp)
}
