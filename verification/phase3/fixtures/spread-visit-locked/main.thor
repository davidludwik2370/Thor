package main
import "core:fmt"

main :: proc() {
    rows :> [][]int{{1,2},{},{2,3}}
    flat ~:= [..row for row in rows]
    fmt.println(flat)
}
