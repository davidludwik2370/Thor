package main
import "core:fmt"

main :: proc() {
    Kinds :: enum {waiting,busy}
    k:Kinds = .waiting
    fmt.println(k)
}
