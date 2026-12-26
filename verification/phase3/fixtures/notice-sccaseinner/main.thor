package main
import "core:fmt"

main :: proc() {
    x:=6
    switch x {case 6:x:=x+1;fmt.println(x);case:fmt.println(0)}
    fmt.println(x)
}
