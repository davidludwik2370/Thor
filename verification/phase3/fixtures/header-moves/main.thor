package main
import "core:fmt"

main :: proc() {
    a:=f"old {1}"
    b:=""
    b=a
    a=f"new {2}"
    fmt.println(a,b)
    delete(b)
    delete(a)
}
