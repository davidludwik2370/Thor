package main
import "core:fmt"
A,B :: #switch N {case 3: X,Y
case: missing,missing}
N :: 3
X :: 1
Y :: "value"
main :: proc() {
    fmt.println(A,B)
}
