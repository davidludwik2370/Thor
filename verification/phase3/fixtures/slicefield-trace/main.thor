package main
import "core:fmt"
Row :: struct { count: int, items: []int }
make_row :: proc(xs:[]int) -> Row {
 return Row{len(xs),xs}
}
main :: proc() {
 a := [3]int{1,2,3}
 x := make_row(a[1:])
 x.items[-1] = 88
 fmt.println(x)
 fmt.println(a)
}
