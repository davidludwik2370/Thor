package main
import "core:fmt"

main :: proc() {
    flat :: [..[2]int{i,i+1} for i in 1..=3]
    fmt.println(flat[0])
    fmt.println(len(flat))
}
