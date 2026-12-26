package main
import "core:fmt"
import "thor:big"
main :: proc() {
    a ~:= Integer(8)
    b ~:= Integer(12)
    a, b = b, a + 2
    a += 3
    b *= 2
    fmt.println(a == 15, b == 20)
}
