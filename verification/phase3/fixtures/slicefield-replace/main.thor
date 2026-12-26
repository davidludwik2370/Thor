package main
import "core:fmt"
Row :: struct { count: int, items: []int }
main :: proc() {
 a := [3]int{5,6,7}
 row := Row{1,a[1:]}
 sealed :> row
 cp := sealed
 cp.count = 7
 b := [2]int{8,9}
 cp.items = b[:]
 cp.items[0] = 12
 fmt.println(cp)
 fmt.println(a)
 fmt.println(b)
}
