package main
import "core:fmt"
increase :: proc(xs: []int) { for &v in xs { v += 1 } }
set :: proc(dst: ^int) { dst^ = 7 }
calc :: fn(input: []int) -> int { y: int; set(&y); local ~:= make([]int,len(input)); copy(local,input); increase(local); return y+local[0] }
C :: #run calc([]int{1,2})
#assert(C == 9)
main :: proc() {
    a := []int{4,5}
    fmt.println(C,calc(a),a)
}
