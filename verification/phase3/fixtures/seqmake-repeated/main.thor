package main
import "core:fmt"
main :: proc() {
    n := 1
    for i in 0..<3 {
        a ~:= make([]int, n+1)
        a[i] = n
        defer fmt.println(a)
        n += 1
    }
}
