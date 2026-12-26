package main
import "core:fmt"
A :: B * 2
B :: "na" + "!"
LIMIT :: #config(STEPS, 2 + 1)
MATCH :: #switch LIMIT {
case < 2: "short"
case: "long"
}
main :: proc() {
    fmt.println(A, MATCH, LIMIT)
}
