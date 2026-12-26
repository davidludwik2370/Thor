package main
import "core:fmt"
Row :: struct { count: int, items: []int }
main :: proc() {
 a := [3]int{5,6,7}
 row := Row{1,a[1:]}
 cp := row
 cp.count = 7
 cp.items[0] = 23
 fmt.println(row)
 fmt.println(cp)
 fmt.println(a)
}
