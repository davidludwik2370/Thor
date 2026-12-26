package main
import "core:fmt"
offset :: fn($T:typeid,x:T,$N:int)->T {when N==0 {return x} else {return x+N}}
main :: proc() {
    fmt.println(offset(int,3,0),offset(int,3,2),offset(int,3,4))
}
