package main
import "core:fmt"
Row :: struct { count: int, items: []int }
Pair :: struct { first, second: Row }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{8,9}
 pair := Pair{second=Row{2,b[:]}, first=Row{1,a[1:]}}
 cp := pair
 cp.first.count = 12
 cp.second.items[1] = 14
 fmt.println(pair)
 fmt.println(cp)
}
