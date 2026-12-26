package main
import "core:fmt"
R :: struct {n:u128,tag:i8,rate:f64}
main :: proc() {
    r:=R{55340232221128654851,-3,10.5}
    fmt.println(r.n, r.tag, r.rate)
}
