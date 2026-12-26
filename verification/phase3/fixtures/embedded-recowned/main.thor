package main
import "core:fmt"
main :: proc() {
    Box :: struct { n: Integer }
    x := Integer(8)
    b := Box{x}
    header := b
    separate := header.n
    delete(x)
    delete(b.n)
    _ = header
    fmt.println(separate == 8)
    delete(separate)
}
