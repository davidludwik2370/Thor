package main
import * "thor:basic"
main :: proc() {
    a, b: Integer = 2, 5
    defer delete(a)
    defer delete(b)
    for pos in 0..<3 {
        print(f"{pos}={a}", end=".")
        a, b = b, a*b
    }
}
