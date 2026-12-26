package main
import "core:fmt"
import "core:time"
main :: proc() {
    x := time.Duration(-7)
    fmt.println(int(x/3), int(x%3),int(3*x))
}
