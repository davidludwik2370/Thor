package main
import "core:fmt"
choose :: fn($T:typeid, x:T) -> T { when T != bool { return x+1 } else { return !x } }
main :: proc() {
    fmt.println(choose(int,8),choose(bool,true))
}
