package main
import "core:fmt"
D :: distinct f32
new_angle :: proc(x:D = 1.25)->D {return x*2}
main :: proc() {
    fmt.println(new_angle(), new_angle(0.5))
}
