package main
import "core:fmt"

Inner :: struct { data: []int }
Bundle :: struct { marker: int, inner: Inner, part: []int }

@(contract={.return_view(result.part, xs), .return_owned(result.inner.data), .read(xs)})
split :: proc(xs: []int) -> (result: Bundle) {
    result.marker = 17
    result.inner.data = make([]int, 2)
    defer fmt.println(result.marker)
    result.part = xs[1:]
    return
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    b := split(a)
    c := b
    c.inner.data[1] = 47
    fmt.println(b.part[0])
    delete(a)
    fmt.println(b.inner.data[1])
    delete(c.inner.data)
}
