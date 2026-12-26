package main
import "core:fmt"
outer :: proc($T:typeid,x:int) -> int { twice :: proc(y:int) -> int { one :: proc(z:int) -> int { when T == bool {return z} else {return z+1} }; return one(one(y)) }; return twice(x) }
main :: proc() {
    fmt.println(outer(bool,3),outer(int,3))
}
