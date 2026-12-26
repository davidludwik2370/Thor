package main
import "core:fmt"

main :: proc() {
    @(unused) pure:=2
    @(vet_ignore={.pure,.pure}) y:=3
    fmt.println(y)
}
