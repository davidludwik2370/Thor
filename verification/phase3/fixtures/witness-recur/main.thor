package main
import "core:fmt"
again :: fn($T:typeid, v:T, n:int)->T { if n > 0 {return again(T,v,n-1)}; return v }
main :: proc() {
    fmt.println(again(int,7,3),again(bool,true,2))
}
