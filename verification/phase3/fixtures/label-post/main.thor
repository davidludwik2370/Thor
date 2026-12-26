package main
import "core:fmt"
label :: fn(s: string) -> string { return f"ok:{s}" if len(s)>0 else f"empty" }
main :: proc() {
    x ~:> label("cat")
    fmt.println(x)
}
