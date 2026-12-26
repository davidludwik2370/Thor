package main
import "core:fmt"
Row :: struct { count: int, items: []int }
Pair :: struct { left, right: Row }
main :: proc() {
 a := [2]int{9,10}
 b := [2]int{11,12}
 sealed :> Pair{Row{1,a[:]},Row{2,b[:]}}
 cp := sealed
 cp.left.items = b[:]
 cp.left.count = 4
 cp.left.items[0] = 222
 fmt.println(cp)
 fmt.println(sealed)
}
