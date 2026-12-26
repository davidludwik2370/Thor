package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
fast :: proc(x:Length)->(n:Meter) {return x+3}
main :: proc() {
    fmt.println(fast(4))
}
