package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    a ~:= [..row for row in rows if len(row)==0]
    fmt.println(len(a))
}
