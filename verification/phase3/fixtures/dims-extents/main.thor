package main
import "core:fmt"
main :: proc() {
    N :: 1+1
    a,b: [N]int
    a[0] = 3
    b[1] = a[0]+4
    fmt.println(a)
    fmt.println(b)
    flags: [N][2]bool
    fmt.println(flags)
}
