package main
import "core:fmt"

main :: proc() {
    x:=0
    x=switch {case true:7
case:panic("bad")}
    fmt.println(x)
}
