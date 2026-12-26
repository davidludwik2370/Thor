package main
import "core:fmt"
main :: proc() {
    xs := [2, 3, 4]
    results ~:= [x ** 2 for x in xs if x > 2]
    fmt.println(9 in results)
}
