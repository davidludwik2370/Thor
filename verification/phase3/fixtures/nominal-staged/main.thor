package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
check :: fn(v:Length)->int {return int(v)+1}
main :: proc() {
    v := #run check(Length(3))
    fmt.println(v)
}
