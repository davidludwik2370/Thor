package main
import "core:fmt"

main :: proc() {
    x:=1
    { x:=2;defer fmt.println(x);x=4 }
    fmt.println(x)
}
