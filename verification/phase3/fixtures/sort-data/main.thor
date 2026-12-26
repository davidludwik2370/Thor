package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a := []int{-1,0,7,2}
    x ~:= basic.sorted(data=a)
    fmt.println(x)
}
