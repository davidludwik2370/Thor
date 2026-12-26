package main
import "core:fmt"
choose :: fn(x: $T) -> T { when T == int { return x+1 } else { return x } }
main :: proc() {
    fmt.println(choose(8),choose(true))
}
