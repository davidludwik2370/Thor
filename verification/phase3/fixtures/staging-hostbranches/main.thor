package main
import "core:fmt"
choose :: fn(x: int) -> int {
    if x < 3 { return x }
    return 9
}
main :: proc() {
    x := #run choose(3)
    fmt.println(x, 3 + #run choose(2))
}
