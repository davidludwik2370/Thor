package main
import "core:fmt"
pick :: proc(n:int)->(int,string) {return switch n {case 1:7,"ok"
case:panic("no")}}
main :: proc() {
    a,b:=pick(1)
    fmt.println(a,b)
}
