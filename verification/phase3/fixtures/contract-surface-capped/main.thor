package main
import "core:fmt"

@(contract={.write(xs)})
head :: proc(#ro xs: []int) -> int {
    alias :> xs
    return alias[0]
}

@(contract={.read(src)})
relay :: proc(src: []int) -> int { return head(src) }

main :: proc() {
    data ~:= make([]int, 1)
    data[0] = 31
    view :> data
    fmt.println(head(data))
    fmt.println(head(view))
    fmt.println(relay(data))
}
