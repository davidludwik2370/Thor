package main
import "core:fmt"
TEXT :: #run version()
VALID :: #run matches(TEXT)
version :: proc() -> string { return "demo" }
main :: proc() { fmt.println(TEXT, VALID) }
