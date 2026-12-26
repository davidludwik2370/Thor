package main
import "core:fmt"

main :: proc() {
    n:=9
    { @(unused) n:=n+1 }
    fmt.println(n)
}
