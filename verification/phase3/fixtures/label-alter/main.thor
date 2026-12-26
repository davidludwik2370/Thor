package main
import "core:fmt"
label :: fn(s: string, flag: bool) -> string { flag ? f"a{s}" : f"b{s}" }
main :: proc() {
    x ~:= label("cat",false)
    fmt.println(x)
}
