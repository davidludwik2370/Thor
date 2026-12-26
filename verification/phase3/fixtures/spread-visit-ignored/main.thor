package main
import "core:fmt"

main :: proc() {
    flat :: [..[2]int{i,i} for i in 0..<0]
    fmt.println(len(flat))
}
