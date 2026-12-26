package main
import "core:fmt"
report :: proc(x,y,z: int) -> int { return x*100 + y*10 + z }
main :: proc() {
    a ~:= make([dynamic]int,1,4)
    fmt.println(report(len(a), append(&a,2), len(a)))
}
