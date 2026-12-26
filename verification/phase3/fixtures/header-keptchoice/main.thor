package main
import "core:fmt"

values :: proc(b:bool)->(string,int){return switch {case b:f"value {2}",2
case: f"next {3}",3}}
main :: proc() {
    s,n:=values(false)
    fmt.println(s,n)
    delete(s)
}
