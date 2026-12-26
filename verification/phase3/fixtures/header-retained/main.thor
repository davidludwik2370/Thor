package main
import "core:fmt"

word :: proc(n:int)->string{return f"number {n}"}
main :: proc() {
    s:=word(8)
    fmt.println(s)
    delete(s)
}
