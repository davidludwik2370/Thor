package main
import "core:fmt"

main :: proc() {
    s:string="start"
    s = "after"
    fmt.println(s)
}
