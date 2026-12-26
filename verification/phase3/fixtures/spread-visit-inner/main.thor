package main
import "core:fmt"

main :: proc() {
    c :: 2
    flat :: [..[2]int{i,i+c} for i in 1..=3]
    fmt.println(flat[1])
    fmt.println(len(flat))
}
