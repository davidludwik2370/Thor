package main
import "core:fmt"

values :: proc()->(string,int){return f"value {2}",2}
main :: proc() {
    s,n:=values()
    fmt.println(s,n)
    delete(s)
}
