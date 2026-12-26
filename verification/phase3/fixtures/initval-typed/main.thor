package main
import "core:fmt"
A :: [2]int{2,4}
B :: [x+1 for x in A]
C :: B ++ [7]
main :: proc() {fmt.println(C, C[-1])}
