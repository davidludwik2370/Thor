package main
import "core:fmt"
pair :: proc() -> (int, int) { return 4, 5 }
main :: proc() {
    p,q: int = pair()
    x,y: int = q,p
    x += y
    fmt.println(x,y,p,q)
}
