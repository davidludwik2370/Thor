package main
import "core:fmt"
makecopy :: fn(xs: []int) -> int {
 a := [2]int{}
 n := copy(a[:],xs)
 return a[0]+n
}
main :: proc() {
 a := [5]int{1,2,3,4,5}
 fmt.println(makecopy(a[:]))
}
