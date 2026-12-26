package main
import "core:fmt"
pass :: proc($T: typeid, x: T) -> T { return x }
w :: proc($T:typeid,x:T)->T { return pass(T, x=x) }
main :: proc() {
    fmt.println(w(string,"right"),w(int,12))
}
