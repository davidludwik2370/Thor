package main
import "core:fmt"

main :: proc() {
    s:=f"live {3}"
    b:=s
    fmt.println(b)
    delete(s)
    s="later"
    fmt.println(s)
}
