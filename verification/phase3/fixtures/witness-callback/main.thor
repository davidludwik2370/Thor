package main
import "core:fmt"
apply :: fn($T:typeid, x:T, op:fn(T)->T) -> T { op(x) }
inc :: fn(a:int) -> int { a + 2 }
main :: proc() {
    fmt.println(apply(int,7,inc))
}
