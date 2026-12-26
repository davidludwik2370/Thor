package main
import "core:fmt"

main :: proc() {
    delete(make([]int,2))
    fmt.println("ok")
}
