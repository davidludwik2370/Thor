package main
import "core:fmt"
f :: fn(s:string, b:bool) -> string { v := f"ok"; j := f"j"; delete(j); delete(v); return f"ok" }
main :: proc() {
    x ~:= f("abc", true)
    fmt.println(x)
}
