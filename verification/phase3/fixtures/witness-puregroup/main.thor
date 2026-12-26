package main
import "core:fmt"
keep :: fn($T:typeid, a,b:T) -> T { b }
main :: proc() {
    fmt.println(keep(int,1,2),keep(bool,true,false))
}
