package main
import "core:fmt"
Nums :: []int
Bag :: struct { ok:bool, data:Nums, pinned:bool }
main :: proc() {
 a := [2]int{3,4}
 row := Bag{pinned=true, data=a[:]}
 cp := row
 cp.data[1] = 5
 fmt.println(row)
 fmt.println(Bag{})
}
