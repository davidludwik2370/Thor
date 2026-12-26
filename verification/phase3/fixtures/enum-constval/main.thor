package main
import "core:fmt"
N :: 4
Level :: enum {a = N, b = a+3, c = b+N }
main :: proc() {
    fmt.println(int(Level.a), int(Level.b), int(Level.c))
}
