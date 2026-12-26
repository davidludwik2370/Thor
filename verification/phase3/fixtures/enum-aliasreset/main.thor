package main
import "core:fmt"
High :: enum u8 {a=3,b=3,c}
main :: proc() {
    fmt.println(int(High.c), High.b)
}
