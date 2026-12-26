package main
import "core:fmt"
nested :: proc(x:int) -> (total:int) {
    defer total += 1000
    outer: for i in 0..<3 {
        defer total += 100
        for j in 0..<3 {
            defer total += 10
            if j==1 && x>0 {continue outer}
            if i==2 || j==2 {break outer}
            total += 1
        }
    }
    return
}
main :: proc(){fmt.println(nested(0),nested(1))}
