package main
import "core:fmt"
Box :: struct { value: Rational }
take_copy :: proc(b: Box) -> Rational { return b.value }
main :: proc() {
    box := Box{Rational(2, 7)}
    x := take_copy(box)
    delete(box.value)
    fmt.println(x == Rational(2, 7))
    delete(x)
}
