package main
import "core:fmt"
f :: fn($T:typeid, x:T) -> T {when T == bool {return !x} else {return x+2}}
YES :: #run f(bool,false)
SEVEN :: #run f(int,5)
main :: proc() {
    fmt.println(YES,SEVEN,f(int,8))
}
