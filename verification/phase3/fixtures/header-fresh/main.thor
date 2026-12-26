package main
import "core:fmt"

main :: proc() {
    s:string
    s=f"new {2}"
    fmt.println(s)
    delete(s)
}
