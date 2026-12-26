package main
import "core:fmt"
import "calc" / answer, twice
import * "leaf"

main :: proc() {
    fmt.println(bump(answer(5)) + calc.twice(3) + twice(1))
}
