package main
import "core:fmt"
import ti "thor:intrinsics"

apply :: proc(x: $T, f: $F, $R: typeid = ti.result_type_of(f(x))) -> R {
    return f(x)
}

mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}
plus :: proc(n: int) -> int {
    fmt.println(31)
    return n+1
}
negative :: proc(n: int) -> bool {
    fmt.println(32)
    return n < 0
}
main :: proc() {
    fmt.println(apply(mark(4), plus))
    if apply(mark(7), negative) { fmt.println(8) } else { fmt.println(9) }
    fmt.println(apply(mark(5), plus, R=int))
}
