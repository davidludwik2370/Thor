package main
import "core:fmt"

main :: proc() {
    a,b:="α","💡"
    a,b=b,a
    fmt.println(a,b,len(a),len(b))
}
