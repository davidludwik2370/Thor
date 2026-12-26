package main
import "core:fmt"
main :: proc() {
    src :> []int{1, 2, 3, 4}
    part :> src[1:]
    dest ~:= make([]int, len(part))
    copy(dest, part)
    fmt.println(dest)
}
