package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    a ~:= [..rows[i][-1:] for row,i in rows if len(row) > 0]
    fmt.println(a)
}
