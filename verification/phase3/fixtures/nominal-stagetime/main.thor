package main
import "core:fmt"
import "core:time"
twice :: fn(d:time.Duration)->time.Duration {d*2}
main :: proc() {
    x := #run twice(time.Second)
    fmt.println(x, type_of(x)==time.Duration)
}
