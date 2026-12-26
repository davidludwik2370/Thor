package main
import "core:fmt"
import "core:math"
place :: fn(x: int, loc :> #caller_location) -> int { return x + int(loc.line) }
main :: proc() {
    fmt.println(place(0))
    fmt.println(#run place(0))
}
