package main
import "core:fmt"

main :: proc() {
    @(unused) immutable:=2
    @(vet_ignore={.immutable}) n:=1
    fmt.println(n)
}
