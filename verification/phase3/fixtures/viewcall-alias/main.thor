package main
import "core:fmt"
Nums :: []int
sum :: proc(#ro xs: Nums) -> int {
 n := 0
 for x in xs { n += x }
 return n
}
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 b[1] = sum(lock)
 fmt.println(b)
}
