package main
import "core:fmt"
factor :: fn(x: int) -> int { 2*x }
SIZE :: factor(2)
main :: proc() {
    row: [SIZE]int
    row[-1] = 6
    col: [SIZE+1]int = [SIZE+1]int{}
    col[1] = row[-1]
    fmt.println(row)
    fmt.println(col)
}
