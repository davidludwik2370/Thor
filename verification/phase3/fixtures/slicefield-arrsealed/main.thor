package main
import "core:fmt"
Row :: struct { count: int, items: []int }
main :: proc() {
 a := [2]int{3,4}
 rows :> [2]Row{Row{1,a[:]},Row{2,a[1:]}}
 cp := rows[0]
 cp.count = 9
 a[1] = 7
 fmt.println(cp)
 fmt.println(rows)
}
