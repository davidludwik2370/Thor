package main
import "core:fmt"
tick :: proc(n: int) -> int {
    fmt.println(n)
    return n
}
main :: proc() {
    data := [10, 20]
    for k in 3..<5 {
        data[tick(0)], data[tick(1)] = (switch tick(k) {
        case 3: break
        case: tick(data[1]), tick(data[0])
        })
        fmt.println(data)
    }
    for i in 1..=3 {
        switch i {
        case 1: break
        case 2: continue
        case: fmt.println(31)
        }
        fmt.println(i)
    }
}
