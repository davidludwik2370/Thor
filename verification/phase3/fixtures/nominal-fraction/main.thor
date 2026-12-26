package main
import "core:fmt"
import "core:time"
main :: proc() {
    fmt.println(time.Duration(1250),time.Duration(-1250000),time.Duration(3605000000012),time.Duration(0))
}
