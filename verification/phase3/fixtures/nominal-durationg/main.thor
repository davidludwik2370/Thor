package main
import "core:fmt"
import "core:time"
ident :: proc(x:$T)->T {return x}
main :: proc() {
    fmt.println(ident(time.Minute),ident(i64(1)))
}
