package main
import "core:fmt"
Number :: int
up :: proc(x:Number) -> Number {return x+1}
flip :: proc(x:bool) -> bool {return !x}
over :: proc{up,flip}
lift :: proc(x:$T) -> T {return x}
add :: proc(x:int, y:int=3) -> int {return x+y}
odd :: proc(n:int) -> bool {if n==0 {return false}; return even(n-1)}
even :: proc(n:int) -> bool {if n==0 {return true}; return odd(n-1)}
main :: proc(){
    n := 7
    fmt.println(over(n),lift(n),add(n),odd(n))
}
