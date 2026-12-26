package main
import "core:fmt"
mark :: proc(x: int) -> int { fmt.println(x); return x }
family :: proc(x: int) -> [3]int { fmt.println(x); return [3]int{3, 4, 5} }
main :: proc() {
    fmt.println(mark(3) in [mark(3), mark(7), mark(8)])
    fmt.println(mark(9) not_in family(10))
    fmt.println(false && mark(11) in [mark(12)])
    fmt.println(true || mark(13) in [mark(14)])
}
