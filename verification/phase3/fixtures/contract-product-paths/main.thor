package main
import "core:fmt"

Left :: struct { data: []int }
Pair :: struct { a, b: Left }

@(contract={.read(p.b.data), .return_view(rest.data, p.a.data), .read(p.a.data)})
split :: proc(p: Pair) -> (rest: Left) {
    return Left{data=p.a.data[1:]}
}

main :: proc() {
    x := make([]int, 3)
    y := make([]int, 3)
    x[1] = 31
    y[1] = 47
    p := Pair{b=Left{data=y}, a=Left{data=x}}
    t := split(p)
    fmt.println(t.data[0])
    delete(x)
    delete(y)
}
