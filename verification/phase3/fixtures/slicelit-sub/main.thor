package main
import "core:fmt"
sub :: proc() -> []int {
    table :> []int{7, 8, 9}
    return table[1:]
}
main :: proc() {
    r :> sub()
    fmt.println(r)
    fmt.println(sub()[0])
}
