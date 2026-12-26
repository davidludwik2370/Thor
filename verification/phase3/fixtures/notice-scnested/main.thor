package main
import "core:fmt"

main :: proc() {
    x:=1
    { x:=x+2;fmt.println(x);{ x:=x+1;fmt.println(x) } }
    fmt.println(x)
}
