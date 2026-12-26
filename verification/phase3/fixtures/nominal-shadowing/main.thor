package main
import "core:fmt"
import t "core:time"
Duration :: distinct i64
main :: proc() {
    x := Duration(4)
    fmt.println(type_of(x)==t.Duration, t.duration_seconds(t.Duration(x))== 4e-9)
}
