package main
import "core:fmt"
import ti "thor:intrinsics"

Label :: ti.result_type_of(forward(99))
label :: fn(n: int) -> string { return f"tag={n}" }
forward :: fn(n: int) -> string { return label(n) }
main :: proc() {
    v: Label = forward(4)
    defer delete(v)
    fmt.println(v)
}
