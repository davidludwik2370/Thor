package main
import "core:fmt"
Key :: enum i16 { A=-1, B, C }
Alias :: Key
Table :: [Alias]int
fetch :: proc(t: Table, k: Alias) -> int {
    return t[k]
}
main :: proc() {
    t := Table{.A=10,.B=20,.C=30}
    x := t[Key.A]
    y := fetch(t, .B)
    z := t[.C]
    fmt.println(x,y,z)
    for n,k in t {
        fmt.println(n,k)
    }
}
