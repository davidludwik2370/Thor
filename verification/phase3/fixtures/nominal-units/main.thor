package main
import "core:fmt"
import "core:time"
main :: proc() {
    fmt.println(time.Second, int(time.MAX_DURATION), time.duration_seconds(time.Duration(-1)))
}
