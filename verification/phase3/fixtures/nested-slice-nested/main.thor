package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {}, {2, 3}}
    for row in rows { for value in row { fmt.println(value) } }
}
