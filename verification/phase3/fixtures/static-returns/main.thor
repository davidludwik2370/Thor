package main
import "core:fmt"
pair :: proc(b: bool)->(int,string) {return #switch {case true: (7 if b else 9),"yes"
case: missing}}
main :: proc() {
    a,b:=pair(true)
    fmt.println(a,b)
}
