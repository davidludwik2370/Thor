package main
import "core:fmt"

main :: proc() {
    @(vet_ignore={.immutable}) x:=1
    y:=2
    fmt.println(x+y)
}
