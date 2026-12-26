package main
import "core:fmt"
Mode :: distinct bool
main :: proc() {
    yes := Mode(true)
    no := Mode(false)
    fmt.println(yes==true,yes&&no,!no)
}
