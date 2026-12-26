package main
import "core:fmt"
echo :: fn(x: $X) -> X { x }
apply :: fn(x: $A, op: fn(A) -> A) -> A { op(x) }
via :: fn(b: $T) -> T { apply(b, echo) }
OK :: via(true)
main :: proc() { fmt.println(via(2), OK) }
