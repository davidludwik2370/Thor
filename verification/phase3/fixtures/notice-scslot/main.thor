package main
import "core:fmt"

main :: proc() {
    x:=10
    { old:=&x;x:=2;old^+=x;fmt.println(x) }
    fmt.println(x)
}
