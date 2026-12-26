package main
import "core:fmt"

emit :: proc($N: int) -> int {
    fmt.println(N)
    when N == 5 { return N }
    else { return N }
}

choose :: proc(first: bool) -> int {
    return emit(4) if first else emit(5)
}

main :: proc() {
    fmt.println(choose(true))
}
