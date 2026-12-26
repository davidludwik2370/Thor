package main
import "core:fmt"

@(vet_ignore={.pure})
tick :: proc(counter:^int) -> int {counter^+=1;return counter^}
main :: proc() {
    n:=0
    @(unused) a,b:=tick(&n),tick(&n)
    fmt.println(n)
}
