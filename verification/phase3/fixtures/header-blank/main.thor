package main
import "core:fmt"

main :: proc() {
    a,_:=switch{case true:1,f"hello {2}"
    case:2,f"bye {3}"}
    fmt.println(a)
}
