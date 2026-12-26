package main
import "core:fmt"

main :: proc() {
    @(vet_ignore={.unused,.fn,.fn,}) slot:=1
    slot=3
    fmt.println(slot)
}
