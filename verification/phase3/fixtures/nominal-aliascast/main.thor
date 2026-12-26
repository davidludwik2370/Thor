package main
import "core:fmt"
Base :: int
B :: Base
M :: distinct B
main :: proc() {
    x:= M(4)
    fmt.println(B(x),type_of(x)==M)
}
