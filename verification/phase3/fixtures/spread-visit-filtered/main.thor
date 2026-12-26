package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    a ~:= [..rows[i] for i in -4..<5 if i >= -1 && i < 2]
    fmt.println(a)
}
