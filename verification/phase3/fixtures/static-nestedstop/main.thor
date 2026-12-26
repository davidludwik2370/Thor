package main
import "core:fmt"

main :: proc() {
    x:=switch {case true:3
case: ((unreachable()))}
    fmt.println(x)
}
