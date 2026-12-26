package main
import "core:fmt"

@(contract={.return_owned})
make_row :: proc() -> []int { return make([]int, 3) }

@(contract={.write(xs)})
fill :: proc(xs: []int) { xs[2] = 42 }

@(contract={.read(xs), .return_view(xs)})
suffix :: proc(xs: []int) -> []int {
    if len(xs) < 2 { return xs }
    return suffix(xs[1:])
}

@(contract={.take(xs), .return_owned})
forward :: proc(xs: []int) -> []int { return xs }

@(contract={.consume(xs)})
release :: proc(xs: []int) { delete(xs) }

send :: proc(item: []int) -> []int { return forward(item) }
pass :: proc(y: []int) -> []int { return send(y) }
read_tail :: proc(buf: []int) -> []int { return suffix(buf) }
drop :: proc(buf: []int) { release(buf) }

main :: proc() {
    row := make_row()
    fill(row)
    part :> read_tail(row)
    fmt.println(part[0])
    moved := pass(row)
    drop(moved)
}
