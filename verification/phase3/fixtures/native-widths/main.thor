package main
import "core:fmt"

small :: fn(n: f16) -> f16 { n }
medium :: fn(n: f32) -> f32 { n }
large :: fn(n: f64) -> f64 { n }

main :: proc() {
    half: f16 = 0.1
    single: f32 = 0.1
    double: f64 = 0.1
    fmt.println(small(half))
    fmt.println(medium(single))
    fmt.println(large(double))
    fmt.println(small(2049))
    fmt.println(small(2051))
    fmt.println(medium(16777217))
    fmt.println(medium(16777219))
    fmt.println(large(9007199254740993))
    fmt.println(large(9007199254740995))
    defer fmt.println(medium(-0.0))
    fmt.println(small(0.123456789))
    fmt.println(medium(0.123456789))
    fmt.println(large(0.123456789))
}
