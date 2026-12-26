package main
import "core:fmt"
pick :: fn(n:int)->int { n>0 ? n : 0 }
walk :: proc(x:int)->(total:int) {
    s := [1,2,3]
    defer total += 1000
    outer: for i in 0..<3 {
        defer total += 100
        for j in 0..<3 {
            defer total += 10
            if j==1 && x in s {continue outer}
            if i==2 || j==2 {break outer}
            total += 1
        }
    }
    return
}
main :: proc(){
    n := 2
    fmt.println(walk(1),walk(0),pick(n))
}
