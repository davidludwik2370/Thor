package main
import "core:fmt"
import "thor:basic"
rad :: proc() -> int { fmt.println("rad"); return 16 }
str :: proc() -> string { fmt.println("str"); return "b" }
main :: proc() {
    a,ok := basic._int(base=rad(),s=str())
    fmt.println(a,ok)
}
