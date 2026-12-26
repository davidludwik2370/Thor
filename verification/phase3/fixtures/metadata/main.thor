package main
import "core:fmt"
Callback :: #type proc(n: int, text :> #caller_expression(n)) -> string
capture :: proc(value: int, expr :> #caller_expression(value)) -> string { return expr }
step :: proc() -> int { fmt.println(41); return 2 }
report :: proc(n: int, whole :> #caller_expression, loc :> #caller_location) { fmt.println(whole); fmt.println(int(loc.line)) }
defaulted :: proc(x := 7, text :> #caller_expression(x)) -> string { return text }
optional :: proc(x: int, text := #caller_expression(x)) -> string { return text }
place :: fn(x: int, loc :> #caller_location) -> int { return x + int(loc.line) }
main :: proc() {
    fmt.println(capture(step()+1))
    cb: Callback = capture
    fmt.println(cb(3+4))
    report(1+2)
    alias :: capture
    fmt.println(alias(-3*4))
    fmt.println(defaulted())
    fmt.println(optional(3+4, capture(8)))
    fmt.println(#run place(1))
}
