package main
import "core:fmt"
choose :: proc($T:typeid, a,b:T, $take:bool) -> T { when take { return a } else {return b} }
main :: proc() {
    fmt.println(choose(int,2,5,true),choose(int,2,5,false))
}
