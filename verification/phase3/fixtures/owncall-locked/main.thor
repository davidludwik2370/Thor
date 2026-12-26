package main
import "core:fmt"

main :: proc() {
    a~,b~ :> make([]int, 2),make([]int, 1)
    fmt.println(a,b)
}
