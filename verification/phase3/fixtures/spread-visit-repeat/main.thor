package main
import "core:fmt"

main :: proc() {
    for n in 0..<3 { row ~:= [i for i in 1..=n]
    flat ~:= [..row for _ in 0..<2]
    fmt.println(len(flat)) }
}
