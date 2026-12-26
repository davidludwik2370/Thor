package main
import "core:fmt"

flat :: [..[2]int{i,i+1} for i in 1..=3 if i>1]

main :: proc() {
    fmt.println(flat[0])
    fmt.println(len(flat))
}
