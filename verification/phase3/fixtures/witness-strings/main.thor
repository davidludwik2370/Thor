package main
import "core:fmt"
pass :: proc($T: typeid, x: T) -> T { return x }
main :: proc() {
    fmt.println(pass(string,"echo"))
}
