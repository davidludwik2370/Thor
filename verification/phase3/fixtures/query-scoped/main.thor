package main
import "core:fmt"
import ti "thor:intrinsics"

Label :: ti.result_type_of(forward(99))
label :: fn(n: int) -> string { return f"tag={n}" }
forward :: fn(n: int) -> string { return label(n) }
main :: proc() {
    n: Label = forward(1)
    defer delete(n)
    v ~:> forward(len(n))
    fmt.println(v)
}
