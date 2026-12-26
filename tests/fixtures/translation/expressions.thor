package main
import "core:fmt"
V :: struct {x,y: int}
main :: proc() {
    i := 2
    a := [1,2,3]
    s := a[:]
    b := i in a
    c := i not_in s
    d := min(**a)
    h,ok := max(..s)
    p := i ** 3
    q := i > 0 ? 7 : 9
    x := V{2,3}
    y := V{3,5}
    z := x + y
    t := "ab" * 3
    k := [1,2] ++ [3,4]
    for n: i16 in 0..<3 { fmt.println(n) }
    for v, (j: u8) in s { fmt.println(v,j) }
    fmt.println(a,b,c,d,h,ok,p,q,z,t,k)
}
