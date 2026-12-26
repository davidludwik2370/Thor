package main
import "core:fmt"

main :: proc() {
    a,b:=2,3
    { a,b:=b,a;fmt.println(a,b) }
    fmt.println(a,b)
}
