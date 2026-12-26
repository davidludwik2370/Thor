package main
import "core:fmt"
l :: fn(n:int) -> string { f!"v{n}" }
main :: proc() {
    x ~:= l(3)
    fmt.println(x)
}
