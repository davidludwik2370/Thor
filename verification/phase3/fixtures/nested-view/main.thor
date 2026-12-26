package main
import "core:fmt"

main :: proc() {
    head :: proc(v:[]int) -> int { return v[0] }
    x := [7,8]
    y :> [2,3]
    fmt.println(head(x[:]),head(y[:]))
}
