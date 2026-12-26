package main
import * "thor:basic"
main :: proc() {
    x, y: Integer = 9, 12
    defer delete(x)
    defer delete(y)
    for j in 1..<4 {
        print(f"{j}: {y:,}.", end="!")
        x, y = x+y, x
    }
}
