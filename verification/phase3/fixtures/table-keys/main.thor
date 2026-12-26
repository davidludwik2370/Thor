package main
import "core:fmt"
main :: proc() {
    value := map[int]int{i=i*i for i in -2..=1}
    defer delete(value)
    alias := value
    fmt.println(alias[-2], alias[1], alias[2], -1 in value, len(alias))
}
