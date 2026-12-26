package main
import "core:fmt"

main :: proc() {
    m ~:= map[int]int{i=i*10 for i in 1..=2}
    merged ~:= map[int]int{..m for _ in 0..<3}
    fmt.println(merged[2])
    fmt.println(len(merged))
}
