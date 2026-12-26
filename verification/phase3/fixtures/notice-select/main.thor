package main
import "core:fmt"

main :: proc() {
    @(unused) x:=1
    when true {fmt.println(7)} else {fmt.println(x)}
}
