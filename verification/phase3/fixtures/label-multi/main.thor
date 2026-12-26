package main
import "core:fmt"
label :: fn(x,y:string) -> string { f"{x} {y}" }
main :: proc() {
    v ~:= label(f"left",f"right")
    fmt.println(v)
}
