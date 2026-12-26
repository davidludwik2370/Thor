package main
import "core:fmt"
main :: proc() {
    State :: struct { xs: [3]int }
    N :: 3
    NEG :: -2
    state: State
    sum := NEG
    for &x, i in state.xs { x = i + N }
    for val in state.xs { sum += val }
    a := []int{10,20,30}
    for x in a[1:3] { sum += x }
    for i in 0..<len(a) { sum += i }
    fmt.println(sum)
}
