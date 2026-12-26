package main

@(contract={.read(src)})
peek :: proc(src: []int) {
    _ = src[1]
}

@(contract={.exclusive(xs)})
edit :: proc(xs: []int) {
    xs[1] = 12
}

@(contract={.consume(xs)})
release :: proc(xs: []int) {
    delete(xs)
}

main :: proc() {
    data := make([]int, 2)
    edit(data)
    peek(data)
    release(data)
}
