package main
import "core:fmt"

main :: proc() {
    a:=3
    b:=4
    a,b = (#switch {case true:break
case:2,1})
    fmt.println(a,b)
}
