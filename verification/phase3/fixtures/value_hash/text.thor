package main
import "thor:basic"

main :: proc() {
    hello :> basic.hash("hello", algorithm=.FNV64a)
    basic.print(hello, basic.hash("", algorithm=.FNV64a))
    basic.print(basic.hash("hello", algorithm=.FNV64a, seed=7))
}
