package main
import "core:fmt"

main :: proc() {
    words := []string{"pear", "apple", "plum"}
    first, ok := min(..words)
    last := max("rose", ..words)
    fmt.println(first,last,ok)
}
