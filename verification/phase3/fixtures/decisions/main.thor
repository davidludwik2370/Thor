package main
import "core:fmt"

mark :: proc(v: int) -> int {
    fmt.println(v)
    return v
}

classify :: fn(v: int) -> int {
    switch v {
    case < 0: 11
    case 0, 2..<5: 12
    case >= 3: 13
    case: 14
    }
}

main :: proc() {
    row ~:= make([]int, 3)
    row[0] = 22
    x := 7
    row[mark(0)], x = switch mark(3) {
    case < mark(2): mark(50), mark(51)
    case 3, 4: mark(x), mark(row[0])
    case >= mark(1): mark(52), mark(53)
    case: break
    }
    fmt.println(row[0])
    fmt.println(x)
    i := 0
    for i < 2 {
        x, row[mark(1)] = switch mark(i) {
        case 0: break
        case: mark(x+1), mark(x)
        }
        i = i + 1
    }
    fmt.println(x)
    fmt.println(row[1])
    y :> mark(-1) in mark(0)..<mark(9) ? mark(40)
                : mark(6) not_in 1..=6 ? mark(41) : mark(42)
    fmt.println(y)
    fmt.println(#run classify(4))
    fmt.println(#runtime classify(x))
}
