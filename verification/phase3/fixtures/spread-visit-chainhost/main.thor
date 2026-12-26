package main
import "core:fmt"

main :: proc() {
    a :: [i for i in 1..=3]
    b :: [i+1 for i in a]
    fmt.println(b[1])
}
