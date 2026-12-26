package main
import "core:fmt"

main :: proc() {
    a :: [..[2]int{i,i+1} for i in 1..=last]
    last :: 3
    fmt.println(len(a))
}
