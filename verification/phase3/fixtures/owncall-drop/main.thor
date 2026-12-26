package main
import "core:fmt"
create :: proc(value: int) -> []int {
    data := make([]int,1)
    data[0] = value
    return data
}
main :: proc() {
    for i in 0..<4 {
        a ~:= create(i)
        defer fmt.println(a[0])
        if i == 1 { continue }
        if i == 2 { break }
        a[0] *= 2
    }
}
