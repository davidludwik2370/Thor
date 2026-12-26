package main
import "core:fmt"
D :: distinct int
main :: proc() {
    v := D(11)
    fmt.println(v/-3,v%-3)
}
