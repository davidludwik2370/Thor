package main
import "core:fmt"
step :: proc(n: int) -> int { fmt.println(n); return n }
describe :: proc(n: int, e :> #caller_expression(n)) -> string { return e }
echo :: proc(n: int, e := #caller_expression(n)) -> string { return e }
main :: proc() {
    fmt.println(describe(step(12)+3))
    fmt.println(echo(1+2))
    fmt.println(echo(2, "override"))
}
