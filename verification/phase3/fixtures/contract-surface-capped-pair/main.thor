package main
import "core:fmt"

@(contract={.write(src), .write(dst)})
copy_one :: proc(#ro src: []int, #mut dst: []int) {
    dst[0] = src[0]
}

main :: proc() {
    a ~:= make([]int, 1)
    b ~:= make([]int, 1)
    a[0] = 17
    copy_one(a, b)
    fmt.println(b[0])
    copy_one(b, b)
    fmt.println(b[0])
}
