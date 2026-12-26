package main
import "core:fmt"
import "core:time"
tick :: proc(c:^int) -> time.Duration { c^+=1; return time.Second }
main :: proc() {
    count := 0
    v:=time.duration_seconds(tick(&count))
    fmt.println(v,count)
}
