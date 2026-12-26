package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a ~:= f"{14}"
    x, ok := basic._int(a)
    fmt.println(x,ok)
}
