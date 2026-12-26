package main
import "core:fmt"

mark :: proc() -> int { fmt.println(41); return 2 }
allocate :: proc() { row ~:= make([]int, 2) }
relay :: proc() { allocate() }
@(no_alloc)
main :: proc() {
    @(unused)
    @(vet_ignore={.immutable}) x := mark()
    @(vet_ignore={.unused, .immutable}) y := 7
    when false { fmt.println(x) }
    if false { relay() }
    fmt.println(y)
}
