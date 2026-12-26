package main
import "core:fmt"
f :: fn(s:string, b:bool) -> string { v := b ? f"ok" : f"no"; delete(v); return f"ok" }
main :: proc() {
    x ~:= f("abc", true)
    fmt.println(x)
}
