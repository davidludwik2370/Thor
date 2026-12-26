package main
import "core:fmt"
import "core:math"
main :: proc() {
    v := #run math.sqrt(2.0)
    fmt.println(v)
}
