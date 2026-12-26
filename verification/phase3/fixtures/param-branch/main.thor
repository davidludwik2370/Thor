package main
import "core:fmt"
pick :: proc($n: int, flag: bool) -> int {
    when n > 0 {
        return n if flag else -n
    } else {
        return bogus
    }
}
main :: proc() { fmt.println(pick(2, false)); fmt.println(pick(4, true)) }
