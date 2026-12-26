package main
import "core:fmt"
Alias :: Distance
Distance :: distinct int
show :: proc(t:Alias) -> Distance {return t * 3}
main :: proc() {
    v:Alias = 2
    fmt.println(show(v), show(Distance(5)))
}
