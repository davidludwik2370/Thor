package main
import "core:fmt"

main :: proc() {
    @(unused) x:=1
    if true {x:=3;fmt.println(x)}
}
