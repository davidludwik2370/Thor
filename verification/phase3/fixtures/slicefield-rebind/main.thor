package main
import "core:fmt"
Row :: struct { count: int, items: []int }
main :: proc() {
 a := [2]int{11,12}
 b := [2]int{21,22}
 x := Row{101,a[:]}
 y := Row{102,b[:]}
 x.items,y.items = y.items,x.items
 x.items[0] = 33
 y.items[1] = 44
 fmt.println(a)
 fmt.println(b)
 fmt.println(x)
 fmt.println(y)
}
