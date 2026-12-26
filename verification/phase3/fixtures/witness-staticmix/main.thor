package main
import "core:fmt"
f :: proc($T:typeid,x:T,$N:int) -> T { when N == 2 {return x+x} else {return x} }
main :: proc() {
    fmt.println(f(int,5,2),f(int,7,1))
}
