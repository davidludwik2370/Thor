package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    a ~:= [..rows[-1][-1:] for row in rows if len(row) > 0]
    fmt.println(a)
}
