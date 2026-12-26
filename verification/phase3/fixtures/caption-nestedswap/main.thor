package main
import "core:fmt"
Part :: struct { tag: string, id: int }
Box :: struct { a, b: Part }
main :: proc() {
    box := Box{Part{"north", 1}, Part{"south",2}}
    box.a, box.b = box.b, box.a
    fmt.println(box)
}
