package main
import "core:fmt"

main :: proc() {
    s,_:=switch {case true:set[int]{4,5},f"yes {3}"
    case:set[int]{2},f"no {2}"}
    fmt.println(len(s),4 in s)
    delete(s)
}
