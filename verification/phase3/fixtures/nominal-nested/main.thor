package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    f :: proc(d:Length) -> Meter {return d + 2}
    fmt.println(f(4))
}
