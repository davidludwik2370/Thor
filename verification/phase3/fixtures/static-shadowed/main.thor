package main
import "core:fmt"
unreachable :: proc()->int{return 7}
main :: proc() {
    x:=switch {case:unreachable()}
    fmt.println(x)
}
