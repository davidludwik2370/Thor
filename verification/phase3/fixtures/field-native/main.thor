package main
import "core:fmt"
main :: proc() {
    text := "λa"
    fmt.println(f"line\n{text:.1s} |{text:'-'^7s}| {0x20:#x}")
}
