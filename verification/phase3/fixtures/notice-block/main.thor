package main
import "core:fmt"

main :: proc() {
    @(unused) x:=1
    when false {fmt.println(x)} else {fmt.println(1)}
}
