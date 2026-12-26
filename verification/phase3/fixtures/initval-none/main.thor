package main
import "core:fmt"
B :: [x for x in 1..<4 if x>9]
main :: proc(){fmt.println(len(B))}
