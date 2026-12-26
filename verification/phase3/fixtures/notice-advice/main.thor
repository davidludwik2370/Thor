package main
import "core:fmt"

main :: proc() {
    @(vet_ignore={.unused,.immutable}) seen:=7
    fmt.println(seen)
}
