package main
import "core:fmt"
keep :: proc(x: int) -> bool { fmt.println(x); return x > 2 }
main :: proc() {
    for i in 1..<3 {
        values ~:= [n for n in 1..=i+2 if keep(n)]
        fmt.println(len(values))
    }
}
