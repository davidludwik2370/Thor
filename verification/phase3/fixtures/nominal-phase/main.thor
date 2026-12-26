package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
step :: proc(v:Meter) -> (x:Meter) {x=v; x+=1; return}
main :: proc() {
    fmt.println(step(2))
}
