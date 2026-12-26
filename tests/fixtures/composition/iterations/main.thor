package main
import "core:fmt"

main :: proc() {
    samples := [2, 7, 1]
    a, b, c := **samples
    total := 0
    outer: for i: i16 in 0..<4 {
        defer total += a
        for j: u8 in 1..<5 {
            defer total += b
            if j == 3 { continue outer }
            if i == 2 { break outer }
            total += c
        }
    }
    fmt.println(total)
}
