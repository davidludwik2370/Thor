package main
import "core:fmt"
fact :: proc($n: int) -> int {
    when n > 1 { return n * fact(n-1) }
    else { return 1 }
}
main :: proc() { fmt.println(fact(5)); fmt.println(fact(4)) }
