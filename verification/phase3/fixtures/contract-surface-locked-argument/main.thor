package main
import "core:fmt"

@(contract={.read(xs)})
head :: proc(#ro xs: []int) -> int {
    alias :> xs
    return alias[0]
}

main :: proc() {
    items ~:= make([]int, 1)
    items[0] = 23
    fmt.println(head(items))
}
