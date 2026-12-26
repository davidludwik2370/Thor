package main
import "core:fmt"

main :: proc() {
    @(unused)
    @(vet_ignore={.unused})
    driver:=1
    fmt.println(3)
}
