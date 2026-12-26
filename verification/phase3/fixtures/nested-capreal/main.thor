package main
import "core:fmt"
f :: proc($T:typeid, value:int) -> int {
    calculate :: fn(n:int) -> int {
        OFFSET :: T(2)
        return int(T(n)) + int(OFFSET)
    }
    return calculate(value)
}
main :: proc() {
    fmt.println(f(f64,3),f(int,8))
}
