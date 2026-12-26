package main
import "core:fmt"

main :: proc() {
    @(vet_ignore="unused, immutable")
    x:=6
    fmt.println(x)
}
