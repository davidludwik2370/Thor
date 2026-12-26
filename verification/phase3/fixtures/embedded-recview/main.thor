package main
import "core:fmt"
main :: proc() {
    Entry :: struct { view: []int, n: Integer }
    values := [2]int{6, 9}
    e := Entry{values[:], Integer(6)}
    frozen :> e
    e.view[0] = 11
    fmt.println(frozen.view[0], frozen.n == 6)
    delete(e.n)
}
