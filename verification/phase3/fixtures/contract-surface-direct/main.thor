package main

@(contract={.return_owned})
fresh :: proc() -> []int { return make([]int, 2) }
@(contract={.consume(xs)})
dispose :: proc(xs: []int) { delete(xs) }

main :: proc() {
    dispose(fresh())
}
