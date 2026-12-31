package main
read :: fn(v: []$T) -> T { v[0] }
sample :: fn(flag: bool) -> int {
    a := make([]int, 3)
    b := make([]int, 3)
    a[0] = 11
    a[1] = 12
    a[2] = 13
    b[0] = 21
    b[1] = 22
    b[2] = 23
    x := a[1:]
    y := b[1:]
    if flag {
        defer { x = y }
        y = a[1:]
    }
    {
        x = y
    }
    delete(b)
    n := read(x)
    delete(a)
    return n
}
main :: proc() {
    _ = sample(true)
    _ = sample(false)
}
