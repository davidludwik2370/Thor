package main
import "core:fmt"

main :: proc() {
    x:>2
    if true {x:=x+3;x+=1;fmt.println(x)}
    fmt.println(x)
}
