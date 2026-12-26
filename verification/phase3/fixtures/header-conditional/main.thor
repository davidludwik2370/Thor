package main
import "core:fmt"

main :: proc() {
    s:="zero"
    for i in 0..<4 {s=switch i {case 0:"this"
    case 1:"next"
    case:break}}
    fmt.println(s)
}
