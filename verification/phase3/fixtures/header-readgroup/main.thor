package main
import "core:fmt"

main :: proc() {
    a,b:="alpha","beta"
    a,b=switch {case true:b,a
    case:unreachable()}
    fmt.println(a,b)
}
