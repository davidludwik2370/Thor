package main
import "core:fmt"
f :: proc($T:typeid, $N:int,x:T=3)->T { return x+N }
main :: proc() {
    fmt.println(f(int,4),f(int,5,2))
}
