package main
import "core:fmt"
watch :: proc(n: int) -> int {
    fmt.println(n)
    return n
}
choose :: proc(n: int) -> int {
    switch watch(n) {
    case: return 100
    case < watch(2), watch(3): return 200
    case watch(4): return 300
    }
}
main :: proc() {
    fmt.println(choose(1))
    fmt.println(choose(3))
    fmt.println(choose(5))
    switch watch(10) {
    case 10:
        defer fmt.println(51)
        fmt.println(50)
        fallthrough
    case watch(30):
        fmt.println(52)
        break
    case: fmt.println(60)
    }
    switch {
    case watch(6) == 5: fmt.println(11)
    case watch(7) == 7: fmt.println(12)
    case: fmt.println(13)
    }
}
