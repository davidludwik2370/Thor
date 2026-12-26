package main
import "core:fmt"
Record :: struct { tag: string }
main :: proc() {
    r := Record{"aπb"}
    fmt.println(r)
    fmt.println(len(r.tag))
}
