package main
import "core:fmt"

main :: proc() {
    a:="x"
    b:=a
    a="different"
    fmt.println(a,b)
}
