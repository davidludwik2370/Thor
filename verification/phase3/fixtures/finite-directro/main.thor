package main
import "core:fmt"
import "core:math" / sqrt
main :: proc() {
    fmt.println(sqrt(2.0),sqrt(f32(2)), sqrt(f16(2)))
}
