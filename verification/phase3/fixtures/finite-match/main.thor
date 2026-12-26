package main
import "core:fmt"

main :: proc() {
    a := [1,2]
    b := [1,2]
    fmt.println(a == b, a != [1,3], [a,b] == [a,a])
}
