package main
import "core:fmt"
Row :: struct { nums: []int }
heading :: fn(n: int) -> Row { return {make([]int, n)} }
main :: proc() {
    b := heading(2)
    defer delete(b.nums)
    b.nums[0] = 4
    fmt.println(b)
}
