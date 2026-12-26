package main
import "core:fmt"

main :: proc() {
    n :: 6
    if true { a :: [i for i in 0..<n]
    n :: 2
    fmt.println(len(a)) }
    fmt.println(n)
}
