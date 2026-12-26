package main
import "core:fmt"
pick :: fn($T: typeid, x: T) -> T { x }
get :: fn($T:typeid,x:T)->T { y := pick(int,7); when T == bool {return x} else {return y+x} }
main :: proc() {
    fmt.println(get(bool,true),get(int,2))
}
