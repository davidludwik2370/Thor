package main
import "core:fmt"
N :: max(**[3]int{2, 5, 1})
LOW :: min(..[]int{3, -2, 7})
EMPTY :: min(..[]int{})
main :: proc() {
    storage: [N]int
    fmt.println(len(storage), LOW, EMPTY)
}
