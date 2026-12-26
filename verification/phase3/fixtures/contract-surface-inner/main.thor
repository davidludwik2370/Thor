package main
import "core:fmt"

@(contract={.return_owned})
fresh :: proc() -> []int { return make([]int, 3) }

main :: proc() {
    if true { a ~:= fresh(); fmt.println(len(a)) }
    fmt.println(1)
}
