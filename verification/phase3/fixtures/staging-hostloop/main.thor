package main
import "core:fmt"
import "thor:big"
product :: proc(n: int) -> Integer {
    x := Integer(1)
    defer delete(x)
    for i in 2..=n { x *= Integer(i) }
    return x
}
N :: #run product(25)
main :: proc() {
    a := #run product(10)
    defer delete(a)
    x := N
    defer delete(x)
    text := big.to_string(x)
    defer delete(text)
    fmt.println(a == Integer(3628800), text)
}
