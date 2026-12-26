package main

import "core:fmt"
import "models" / Reading, pick

mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}

main :: proc() {
    pair :> models.Pair{second = Reading{true, mark(2)}, first = Reading{false, mark(3)}}
    selected :> choose(pair)
    flag :> pick(false, false, true)
    answer :> models.repeat_value(pick(flag, selected.amount, 5), 3)
    fmt.println(answer)
}
