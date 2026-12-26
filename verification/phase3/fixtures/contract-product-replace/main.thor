package main
import "core:fmt"

Inner :: struct { data: []int }
Bundle :: struct { marker: int, inner: Inner, part: []int }

@(contract={.return_view(result.part, xs), .return_owned(result.inner.data), .read(xs)})
split :: proc(xs: []int) -> (result: Bundle) {
    return Bundle{part=xs[1:], inner=Inner{data=make([]int, 2)}, marker=7}
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    b := split(a)
    c := b
    b.inner.data = make([]int, 3)
    b.inner.data[1] = 47
    fmt.println(b.part[0])
    delete(a)
    fmt.println(b.inner.data[1])
    delete(c.inner.data)
    delete(b.inner.data)
}
