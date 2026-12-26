package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
choose :: proc(side:^int) -> Kind {side^ += 1; return .special}
main :: proc() {
    n:=0
    key:=switch choose(&n) {case .ordinary: 3
    case .special: 5
    case .last: 7}
    fmt.println(key,n)
}
