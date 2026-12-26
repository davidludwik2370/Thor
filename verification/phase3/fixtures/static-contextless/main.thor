package main
import "core:fmt"

main :: proc() {
    n:=1
    x:=switch n {case 1:12
case:panic_contextless("stop")}
    fmt.println(x)
}
