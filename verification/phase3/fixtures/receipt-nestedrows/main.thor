package main
import "core:fmt"
Row :: struct { nums: []int }
Pair :: struct { x: Row, y: Row }
rows :: fn(n: int) -> Pair { t := Row{make([]int,n)}; return {t,t} }
main :: proc() {
    n := 2
    t := rows(n)
    defer delete(t.x.nums)
    defer delete(t.y.nums)
    t.x.nums[0] = 9
    fmt.println(t)
}
