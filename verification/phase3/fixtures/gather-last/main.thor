package main
import "core:fmt"
main :: proc() {
    values ~:= [z for z in 9223372036854775807..=9223372036854775807]
    fmt.println(len(values), values[0])
}
