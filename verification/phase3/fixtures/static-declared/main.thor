package main
import "core:fmt"
Alias,T :: #switch {case true:int,bool
case:bad}
main :: proc() {
    n:Alias=3
    b:T=true
    fmt.println(n,b)
}
