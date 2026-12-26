package main
import "core:fmt"

main :: proc() {
    a:=f"a {1}"
    b:=f"b {2}"
    a,b=b,a
    fmt.println(a,b)
    delete(a)
    delete(b)
}
