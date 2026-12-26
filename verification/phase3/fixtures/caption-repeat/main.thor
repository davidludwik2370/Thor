package main
import "core:fmt"
Note :: struct { message: string }
main :: proc() {
    a := Note{"old"}
    for i in 0..<3 { a.message = i == 1 ? "a" : "b"
    fmt.println(a.message) }
}
