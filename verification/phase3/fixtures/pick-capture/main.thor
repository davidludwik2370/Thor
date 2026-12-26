#+build !arm32
package main
import "core:fmt"
show :: proc(x: int, s :> #caller_expression(x)) { fmt.println(s, x) }
main :: proc() { show(2 + 5) }
