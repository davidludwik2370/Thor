package main
import "core:fmt"

Action :: #type fn()
empty :: fn() {}
maybe :: fn(action: Action) {
    if action != nil { action() }
}
main :: proc() {
    maybe(empty)
    maybe(nil)
    fmt.println(7)
}
