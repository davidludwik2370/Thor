package main
import "core:fmt"

main :: proc() {
    @(unused,vet_ignore={.unused,.immutable}) a,b:=1,2
    fmt.println(9)
}
