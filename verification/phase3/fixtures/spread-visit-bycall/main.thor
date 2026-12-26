package main
import "core:fmt"

square :: proc(x:int) -> int { return x*x }

main :: proc() {
    flat :: [..[2]int{i,square(i)} for i in 2..=3]
    fmt.println(flat[1], flat[3])
}
