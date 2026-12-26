package main
import "core:fmt"
Age :: distinct i8
Size :: distinct i8
main :: proc() {
    a := Age(4)
    b := Size(5)
    a,b=Age(b),Size(a)
    fmt.println(a,b)
}
