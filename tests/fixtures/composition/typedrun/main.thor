package main
import "core:fmt"
Paint :: enum { Red, Green, Blue }
Pair :: struct { n: i16, color: Paint }
choose :: proc(x: int) -> Paint {
    switch x {
    case 0: return .Red
    case 1: return .Green
    case: return .Blue
    }
}
f0 :: proc(x: u8) -> u8 { return ((x * x) + 1) }
f1 :: proc(x: i32) -> i8 { return i8(x) }
f2 :: proc(x: int) -> int {
    total := 0
    for i in 0..<x { total += i }
    return total
}
f3 :: proc(x: int) -> Paint { return choose(x) }
f4 :: proc(x: int) -> int {
    if x == 0 { return 1 }
    return x * f4(x-1)
}
f5 :: proc(x: int) -> [3]int { return {x, 2*x, x+1} }
f6 :: proc(x: int) -> Pair { return {i16(x), choose(x)} }
f7 :: proc(x: f64) -> f64 { return x * 0.5 }
f8 :: proc(x: u8) -> i16 { return i16((x - 1)) }
f9 :: proc(x: f32) -> f32 { return x * 0.5 }
main :: proc() {
    v0 := #run f0(20)
    v1 := #run f1(128)
    v2 := #run f2(8)
    v3 := #run f3(3)
    v4 := #run f4(5)
    v5 := #run f5(4)
    v6 := #run f6(1)
    v7 := #run f7(-0.0)
    v8 := #run f8(0)
    v9 := #run f9(15.0)
    fmt.println(v0,v1,v2,v3,v4,v5,v6,v7,v8,v9)
}
