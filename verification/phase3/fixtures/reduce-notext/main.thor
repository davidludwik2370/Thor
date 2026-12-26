package main
import "core:fmt"

main :: proc() {
    word, ok := min(..[]string{})
    fmt.println(word == "",ok)
}
