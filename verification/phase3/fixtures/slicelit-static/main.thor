package main
import "core:fmt"
print_table :: proc() {
    n :: 6
    literal :> []int{1, n-4, 3}
    fmt.println(literal)
}
main :: proc() {
    print_table()
    print_table()
}
