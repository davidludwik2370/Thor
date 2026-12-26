package main
import "core:fmt"
import "core:time"
main :: proc() {
    n:= i64(123)
    a := time.Duration(n)
    fmt.println(type_of(a)==time.Duration, type_of(a) == i64, n==i64(a))
}
