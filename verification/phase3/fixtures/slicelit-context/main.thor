package main
import "core:fmt"
main :: proc() {
    data: []int = {11, 7}
    copy(data, []int{15})
    fmt.println(data)
}
