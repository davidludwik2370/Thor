package main
import "core:fmt"
import "core:time"
main :: proc() {
    a := time.Duration(-1000000001)
    fmt.println(time.duration_seconds(a)== -1.000000001, int(a/time.Second), int(a%time.Second))
}
