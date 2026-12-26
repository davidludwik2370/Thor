package main
import "core:fmt"

main :: proc() {
    s :> set[int]{1,2,1}
    fmt.println(len(s),1 in s)
    delete(s)
}
