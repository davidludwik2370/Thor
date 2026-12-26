package main
import "core:fmt"
import "core:math"
F :: #run math.sqrt(16.0)
G :: #run math.sqrt(F)
#assert(G == 2.0)
main :: proc() {
    fmt.println(F,G)
}
