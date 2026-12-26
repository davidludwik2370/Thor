package main
import "core:fmt"
main :: proc() {
    seq ~:= [dynamic]int{v*v for v in -2..=2}
    keys ~:> set[int]{v for v in seq if v > 0}
    nums ~:= [x+i for x,i in seq]
    fmt.println(seq[-2], len(keys), 1 in keys, 4 in keys, 0 not_in keys, nums[-1])
}
