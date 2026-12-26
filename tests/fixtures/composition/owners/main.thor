package main
import "core:fmt"
import "thor:pure"
clone :: fn(xs: []int) -> []int {
    return pure.clone(xs)
}
main :: proc(){
    a ~:= make([]int,3)
    a[0]=3
    b := a[:]
    c ~:= clone(b)
    a[0]=7
    fmt.println(c[0])
    fmt.println(b[0])
}
