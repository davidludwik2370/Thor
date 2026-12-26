package main
import "core:fmt"
Feet :: distinct f64
Yards :: distinct Feet
main :: proc() {
    x := Feet(3)
    y := Yards(x)
    fmt.println(x == Feet(y))
}
