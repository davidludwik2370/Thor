package main
import "core:fmt"

main :: proc() {
    data := make([]int, 5)
    defer delete(data)
    view := data[1:4]
    if true {
        scratch ~:= make([]int, 1)
        view[1] = 17
        scratch[0] = 2
        fmt.println(data[2])
        fmt.println(scratch[0])
        return
    }
    fmt.println(data[0])
}
