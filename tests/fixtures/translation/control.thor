package main
import "core:fmt"
get :: proc(x:int) -> (int,int,bool) { return x,x+1,x>0 }
maybe :: proc() -> (int,bool) {return 5,true}
trial :: proc(n:int) -> (answer:int) {
    defer answer += 1
    answer = switch n {case 0: 4;case 2: break;case: 9}
    return
}
main :: proc() {
    x := 3
    a,b := get(x) or_else (7,8)
    p := maybe() or_panic
    k := switch x {case 1: 2;case: 8}
    arr := [1,2,3]
    sq := [v*v for v in arr if v>1]
    defer delete(sq)
    fmt.println(a,b,p,k,trial(2),sq)
}
