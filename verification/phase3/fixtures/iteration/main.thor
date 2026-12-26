package main
import "core:fmt"
mark :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    for i:int in mark(1)..=mark(3) {
        if i == 2 do continue
        fmt.println(10+i)
    }
    for j:int in mark(4)..<mark(6) do fmt.println(20+j)
    for k:int in mark(9)..=mark(8) { fmt.println(k) }
    last := 2
    for k:int in 1..=last {
        fmt.println(k+30)
        if k == 2 { last = 3 }
    }
    values ~:= make([]int, 3)
    for v,(index:i8) in values {
        values[1] = 6
        fmt.println(40+v+int(index))
    }
    for i:int in 0..<3 {
        temp ~:= make([]int,2)
        temp[0] = i
        for j:int in 0..=2 {
            if j == 1 { break }
            fmt.println(50+temp[0]+j)
        }
        if i == 1 { break }
    }
}
