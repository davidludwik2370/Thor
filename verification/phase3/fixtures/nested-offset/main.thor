package main
import "core:fmt"
f :: proc($T:typeid, value:int) -> int {
    calculate :: fn(n:int) -> int {
        OFFSET :: T(true)
        return int(T(n)) + int(OFFSET)
    }
    return calculate(value)
}
main :: proc() {
    fmt.println(f(int,7))
}
