package main
import "core:fmt"
K :: enum {a=1,b=1,c=3}
main :: proc() {
    x := K.b
    switch x {case .a: fmt.println(1)
    case .c:fmt.println(0)}
}
