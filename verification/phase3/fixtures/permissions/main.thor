package main
import "core:fmt"

copy_value :: proc(#ro src, #mut dst: []int) {
    dst[0] = src[0] + 3
}

proxy :: proc(left, right: []int) {
    copy_value(left[:], right)
}

main :: proc() {
    a ~:> make([]int, 2)
    b ~:= make([]int, 2)
    proxy(a, b)
    fmt.println(b[0])
}
