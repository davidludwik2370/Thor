package main
import "core:fmt"
id :: fn(value: $T) -> T { value }
first :: fn(a: $T, b: $U) -> T { a }
K :: id(4)
main :: proc() {
    fmt.println(K, id(true), id(12), first(3, false), first(false, 3))
}
