package main
import "core:fmt"
raise :: proc(x: int,n: int) -> int { return -x**n }
val :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    base := 2
    y := base ** base ** 3
    z := -base ** 3
    base **= 4
    saved := val(3) ** val(4)
    tiny := i8(4)
    wrapped := tiny ** 4
    fmt.println(saved, wrapped)
    fmt.println(raise(3, 2), y, z, base)
}
