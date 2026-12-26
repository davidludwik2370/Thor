package main
import "core:fmt"
Day :: distinct i64
step :: fn(x:Day)->Day {x+1}
main :: proc() {
    t := #run step(12)
    fmt.println(t, type_of(t)==Day)
}
