package main
import "core:fmt"

main :: proc() {
    @(unused) item:=2
    @(vet_ignore={.unused}) unused_slot:=3
    fmt.println(5)
}
