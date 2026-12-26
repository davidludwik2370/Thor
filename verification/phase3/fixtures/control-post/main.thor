package main
import "core:fmt"
step :: proc(n: int) -> int { fmt.println("post", n); return n+1 }
main :: proc() {
    for i := 0; i < 4; i = step(i) {
        defer fmt.println("leave", i)
        if i == 0 { continue }
        if i == 2 { break }
        fmt.println("body", i)
    }
    i := 9
    fmt.println("after", i)
}
