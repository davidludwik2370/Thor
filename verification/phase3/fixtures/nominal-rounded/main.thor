package main
import "core:fmt"
import "core:time"
main :: proc() {
    v := time.Duration(9007199254740995)
    fmt.println(time.duration_seconds(v)==9007199.254740994,time.duration_seconds(-v)== -9007199.254740994)
}
