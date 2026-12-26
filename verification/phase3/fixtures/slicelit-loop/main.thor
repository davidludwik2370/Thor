package main
import "core:fmt"
main :: proc() {
    for i in 0..<4 {
        values := []int{i, i+1}
        defer fmt.println(values[0])
        if i == 1 { continue }
        if i == 2 { break }
        values[0] += 10
    }
}
