package main
import seq "core:slice"
import "thor:basic"
mark :: proc(n:int) -> int { basic.print(n); return n }
main :: proc() {
    a := [4]int{4,7,2,5}
    seq.reverse(a[mark(0):mark(4)])
    basic.print(a)
    seq.reverse(a[1:1])
    seq.reverse(a[:1])
    basic.print(basic.sum(a[mark(1):mark(3)]))
}
