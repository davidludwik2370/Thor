package main
import "core:fmt"

main :: proc() {
    s,_:=#switch {case 1==1:set[int]{1,2,1},f"item {3}"
    case:undefined,undefined}
    fmt.println(len(s))
    delete(s)
}
