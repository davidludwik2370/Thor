package main
import "core:fmt"

mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}

main :: proc() {
    n := 12345
    width := 8
    fmt.println(f"{{{n:,d}}}")
    fmt.println(f"{mark(7):0{mark(4)}d}/{mark(2)}")
    fmt.println(f"{n:+{width},d}|{n:#08x}|{n:,.8d}")
    fmt.println(f"{true:t}|{false:T}|{n:T}")
    label ~:= f"n={n}"
    fmt.println(f"{label:'界'^10s}|{label:.3s}")
    fmt.println(len(label))
    named := f"{n:#b}"
    defer delete(named)
    fmt.println(named)
    fmt.println(f`\{n}`)
    fmt.println(len(f"{n:08d}"))
}
