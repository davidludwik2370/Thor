package main
import "core:fmt"
High :: enum u8 {h=255, low=0}
main :: proc() {
    fmt.println(High.h, High.low)
}
