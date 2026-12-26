package main
import "core:fmt"
main :: proc() {
    x := Integer(-7)
    defer delete(x)
    fmt.println(x/3 == -2, x%3 == -1, x%%3 == 2, x>>1 == -4)
    fmt.println((~Integer(5)) == -6, (Integer(5)~3) == 6, Integer(2)**100 > Integer(2)**80)
}
