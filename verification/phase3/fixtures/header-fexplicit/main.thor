package main
import "core:fmt"

main :: proc() {
    a,b:string=f"a {1}",f"b {2}"
    fmt.println(a,b)
    delete(a)
    delete(b)
}
