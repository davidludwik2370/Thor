package main
import "core:fmt"

main :: proc() {
    a:="short"
    a="0123456789abcdef"
    b:=a
    a="0123456789abcdef0123"
    fmt.println(len(a),len(b),b)
}
