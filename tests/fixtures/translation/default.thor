package main
import "core:fmt"
choose :: proc(a,b:$T, less := proc(x,y:T)->bool {return x<y}) -> T {
    return a if less(a,b) else b
}
bigger :: proc(a,b:int)->bool {return a>b}
main :: proc() { fmt.println(choose(7,3),choose(7,3,bigger)) }
