package main
import "core:fmt"

main :: proc() {
    s:=f"name {2}"
    delete(s)
    s=f"value {3}"
    fmt.println(s)
    delete(s)
}
