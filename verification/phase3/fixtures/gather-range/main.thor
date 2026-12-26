package main
import "core:fmt"
main :: proc() {
    ys ~:= [x + 2 for x in -1..<3 if x != 0]
    fmt.println(len(ys), ys[-1])
}
