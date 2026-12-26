package main
import "core:fmt"
f :: fn(s:string, b:bool) -> string { v := f"ok"; if b { delete(v) } else { delete(v) }; return f"ok" }
main :: proc() {
    x ~:= f("abc", true)
    fmt.println(x)
}
