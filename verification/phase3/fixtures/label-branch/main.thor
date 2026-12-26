package main
import "core:fmt"
label :: fn(n: int) -> string { if n>0 { return f"pos.{n}" }; return f"neg.{n}" }
main :: proc() {
    x ~:> label(1)
    y ~:= label(-1)
    fmt.println(x, y)
}
