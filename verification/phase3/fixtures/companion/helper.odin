package main

fetch :: proc(xs: []int, i: int) -> int {
    return xs[i]
}
count :: proc(xs: []int) -> int { return len(xs) }
