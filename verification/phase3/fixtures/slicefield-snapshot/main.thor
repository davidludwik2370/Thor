package main
import "core:fmt"
Row :: struct { count: int, items: []int }
shift :: proc(row:Row, n:int) -> Row {
 row.items[0] = n
 return row
}
main :: proc() {
 a := [2]int{1,2}
 before := Row{31,a[:]}
 after := shift(before,42)
 after.count = 17
 fmt.println(before)
 fmt.println(after)
}
