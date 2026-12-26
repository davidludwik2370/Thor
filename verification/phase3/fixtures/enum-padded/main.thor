package main
import "core:fmt"
Mode :: enum i16 {low = -3, first, high = 12, next}
Row :: struct {hint:u8, mode:Mode, flag:bool, weight:f32}
main :: proc() {
    r:=Row{18,.low,true,4.25}
    fmt.println(r)
}
