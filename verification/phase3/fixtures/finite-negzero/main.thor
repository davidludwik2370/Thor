package main
import "core:fmt"
import "core:math"
main :: proc() {
    n := 0.0
    z := -n
    fmt.println(z, math.sqrt(z), z*-2, z == 0, z/-2, z+z)
}
