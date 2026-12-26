package main
import "core:fmt"

main :: proc() {
    a,b:=1,"first"
    a,b = #switch {case true: 3,"three"
    case:missing}
    fmt.println(a,b)
}
