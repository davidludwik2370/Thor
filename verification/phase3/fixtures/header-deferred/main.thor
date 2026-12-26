package main
import "core:fmt"

say :: proc(x: string){fmt.println(x)}
main :: proc() {
    s:="ping"
    defer say(s)
    s="pong"
    fmt.println(s)
}
