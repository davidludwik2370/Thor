package main
import "core:fmt"

main :: proc() {
    grid := [][][]int{{{1}, {2}}, {{7, 8}}}
    grid[-1][0][0] += 2
    fmt.println(len(grid[0]))
    fmt.println(grid[1][0][0])
}
