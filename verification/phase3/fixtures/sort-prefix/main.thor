package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    a,b := basic._int("+0x42")
    c,d := basic._int("0b")
    fmt.println(a,b,c,d)
}
