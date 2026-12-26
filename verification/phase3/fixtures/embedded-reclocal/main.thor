package main
import "core:fmt"
main :: proc() {
    Pixel :: struct { x, y: int, on: bool }
    p := Pixel{on=true, y=4}
    p.x = p.y + 2
    q :> p
    p.y = 17
    fmt.println(q.x, q.y, q.on, p.y)
}
