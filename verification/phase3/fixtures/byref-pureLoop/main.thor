package main
import "core:fmt"
increase :: proc(xs: []int) { for &v in xs { v += 1 } }
calc :: fn(input: []int) -> int { local ~:= make([]int, len(input)); copy(local,input); increase(local); return local[0] }
main :: proc() {
    xs := []int{2, 4}
    fmt.println(calc(xs), xs)
}
