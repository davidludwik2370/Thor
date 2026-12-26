package main
import "core:fmt"

main :: proc() {
    x,_:=#switch{case true:9,f"compile choice {3}"
    case:undefined,undefined}
    _,x=#switch{case true:set[int]{7},10
    case:undefined,undefined}
    fmt.println(x)
}
