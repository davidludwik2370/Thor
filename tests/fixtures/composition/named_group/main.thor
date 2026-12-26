package main
import "core:fmt"
Kind :: enum { A, B }
Row :: [3]int
choose :: fn(xs: Row) -> (index: int, kind: Kind) {
    for val, i in xs {
        if val > 0 {
            index = i
            kind = .B
            return
        }
    }
    return
}
main :: proc() {
    a := Row{0,5,2}
    i,b := choose(a)
    fmt.println(i,b)
}
