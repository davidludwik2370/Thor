package main
import "core:fmt"
main :: proc() {
    sum := 0
    a := [3]int{1,2,3}
    for _, i in a { sum += i }
    for value, _ in a { sum += value }
    for _ in 0..<2 {
        for _ in 0..<3 { sum += 1 }
    }
    fmt.println(sum)
}
