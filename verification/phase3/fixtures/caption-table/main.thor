package main
import "core:fmt"
Name :: struct { short: string, id: int }
main :: proc() {
    items := [Name{"red", 8}, Name{"blue", 9}]
    fmt.println(items)
    fmt.println(items[-1].short)
}
