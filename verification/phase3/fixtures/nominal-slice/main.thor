package main
import "core:fmt"
import "core:time"
main :: proc() {
    v:=time.Second
    v -= time.Millisecond
    v+= time.Duration(1)
    fmt.println(v, int(v))
}
