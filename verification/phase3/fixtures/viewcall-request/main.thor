package main
import "core:fmt"
offset :: proc(src:[]int) -> []int { return src[1:] }
increment :: proc(items:[]int) -> int { return items[0]+1 }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 view :> offset(lock)
 b[0] = increment(view)
 a[1] = 41
 fmt.println(b)
 fmt.println(view)
}
