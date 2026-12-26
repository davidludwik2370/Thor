package main
import _ "core:fmt" / println
main :: proc() {
    xs ~:= [x for x in -2..=1 if x < 1]
    println(xs)
}
