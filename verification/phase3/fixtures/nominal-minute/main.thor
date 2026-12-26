package main
import "core:fmt"
import "core:time"
main :: proc() {
    fmt.println(time.Nanosecond,time.Microsecond,time.Millisecond,time.Second,time.Minute,time.Hour)
}
