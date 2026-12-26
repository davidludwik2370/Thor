package main

import "core:fmt"

main :: proc() {
    row ~:= [i for i in 2..<4]
    flat ~:= [..row for i in 1..=3 if i != 2]
    fmt.println(flat)
    tags ~:= set[int]{2, 2, 3}
    unique ~:= set[int]{..tags for _ in 1..=2}
    fmt.println(len(unique))
    m ~:= map[int]int{i=i*10 for i in 1..=2}
    merged ~:= map[int]int{..m for _ in 0..<3}
    fmt.println(merged[2])
    empty ~:= [i for i in 1..<0]
    fmt.println(len(empty))
}
