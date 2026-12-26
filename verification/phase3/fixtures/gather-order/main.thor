package main
import "core:fmt"
source :: proc() -> [3]int { fmt.println(8); return [1, 2, 3] }
pick :: proc(x: int) -> bool { fmt.println(x); return x != 2 }
emit :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    values ~:> [emit(x + i + 5) for x, i in source() if pick(x)]
    fmt.println(len(values), values[0], values[-1])
}
