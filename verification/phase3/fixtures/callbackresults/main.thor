package main
import "core:fmt"

Factory :: fn([]int) -> []int
create :: fn(src: []int) -> []int {
    dst := make([]int, 1)
    dst[0] = src[0]+1
    return dst
}
relay :: fn(src: []int, factory: Factory) -> []int {
    return factory(src)
}
main :: proc() {
    input := make([]int, 1)
    input[0] = 41
    result := relay(input, create)
    delete(input)
    fmt.println(result[0])
    delete(result)
}
