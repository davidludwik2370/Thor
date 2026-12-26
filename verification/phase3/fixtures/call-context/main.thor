package main
import "core:fmt"
explain :: proc(first: int, second: int = 3, a :> #caller_expression(first), b :> #caller_expression(second), text :> #caller_expression) {
    fmt.println(first + second)
    fmt.println(a)
    fmt.println(b)
    fmt.println(text)
}
main :: proc() {
    explain(1 + 2)
    explain(second=4, first=5 + 1)
    explain(3, second = 7)
}
