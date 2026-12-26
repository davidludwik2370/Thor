package main
import "core:fmt"
f :: fn(s:string, b:bool) -> string { v := f"ok"; b2 := v; delete(b2); return f"ok" }
main :: proc() {
    x ~:= f("abc", true)
    fmt.println(x)
}
