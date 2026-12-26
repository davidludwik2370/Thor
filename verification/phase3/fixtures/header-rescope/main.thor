package main
import "core:fmt"

main :: proc() {
    s ~:= f"one {1}"
    delete(s)
    s=f"two {2}"
    fmt.println(s)
}
