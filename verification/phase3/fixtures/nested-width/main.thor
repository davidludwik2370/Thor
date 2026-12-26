package main
import "core:fmt"
roundtrip :: proc($T:typeid,x:int) -> int {return int(T(x))}
main :: proc() {
    fmt.println(roundtrip(f32,16777217),roundtrip(f64,16777217),roundtrip(f32,16777219))
}
