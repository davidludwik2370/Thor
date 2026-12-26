package main
import "core:fmt"
mark :: proc(x: int) -> int { fmt.println(x); return x }
select :: proc($choice: bool, x: int, $offset: int) -> int {
    when choice { return x + offset }
    else { return x - offset }
}
main :: proc() {
    fmt.println(select(true, mark(6), 2))
    fmt.println(select(false, mark(7), 1+2))
    fmt.println(select(offset=3, x=mark(9), choice=false))
}
