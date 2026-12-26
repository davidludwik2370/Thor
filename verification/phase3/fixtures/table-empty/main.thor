package main
import "core:fmt"
main :: proc() {
    mapping ~:= map[int]int{x=x+20 for x in 1..<1}
    keys ~:= set[int]{y for y in 0..<4 if y < 0}
    fmt.println(len(mapping), mapping[7], 7 in mapping, len(keys), 2 in keys)
}
