package main
import "core:fmt"
Note :: struct { message: string, number: int }
main :: proc() {
    n: Note
    fmt.println(n)
    fmt.println(n.message == "", len(n.message))
    n.message = "hello"
    fmt.println(n.message)
}
