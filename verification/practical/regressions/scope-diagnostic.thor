package main
bad :: fn(a: []int) -> int {
    { source := a[:] }
    return source[0]
}
main :: proc() {}
