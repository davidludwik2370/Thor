package main
import "core:fmt"

main :: proc() {
    x:=2
    { @(vet_ignore={.unused}) x:=x+2;fmt.println(x) }
    fmt.println(x)
}
