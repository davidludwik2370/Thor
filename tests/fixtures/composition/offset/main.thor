package main
import "core:fmt"
fetch :: proc(x:[]int,i:int)->int{return x[i]}
main :: proc() {
    x:=[]int{2,5,8}
    i:=-1
    v:= x[i]
    fmt.println(v,fetch(x,i))
}
