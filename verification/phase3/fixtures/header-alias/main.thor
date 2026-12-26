package main
import "core:fmt"

main :: proc() {
    a:=f"owned {1}"
    b:=a
    a="new"
    fmt.println(a,b)
    delete(b)
}
