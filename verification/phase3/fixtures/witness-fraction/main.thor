package main
import "core:fmt"
identity :: fn($T:typeid,x:T)->T { x }
main :: proc() {
    fmt.println(identity(f32,1.5),identity(f64,0.125),identity(i32,-3),identity(u8,255))
}
