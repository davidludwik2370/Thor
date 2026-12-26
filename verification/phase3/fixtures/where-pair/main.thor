package main
import "core:fmt"
limit :: 6
choose :: proc($N: int) -> int where N in 3..=limit && N not_in [4, 5] { return N }
main :: proc() {
    fmt.println(choose(3), choose(6))
}
