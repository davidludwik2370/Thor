package main
import "core:fmt"
describe :: proc(value := 3,
    expression := #caller_expression(value),
    call :> #caller_expression,
    location :> #caller_location,
) {
    fmt.println(expression, value, call, location.line)
}
main :: proc(){
    num := 5
    describe(value=num)
    describe(num+2)
    describe()
    describe(num, expression="x")
}
