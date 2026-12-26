package main
import "core:fmt"

main :: proc() {
    s: string
    fmt.println(len(s))
    s="π!"
    fmt.println(s,len(s))
    s=""
    fmt.println(len(s))
}
