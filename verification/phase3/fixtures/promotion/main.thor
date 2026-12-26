package main
import "core:fmt"
Pair :: struct { x: int, y: int }
Nest :: struct { z: int, a: Pair }
read :: proc(using arg: Pair) -> int { return x*10+y }
generic :: proc(using arg: $T) -> int { return y*10+x }
main :: proc() {
    p := Pair{3,4}
    using p
    fmt.println(x)
    x = 7
    fmt.println(p.x)
    p = Pair{5,6}
    x,y = y,x
    fmt.println(read(p))
    fmt.println(generic(p))
    if true {
        p := Pair{1,2}
        fmt.println(x)
        x = 8
        fmt.println(p.x)
    }
    fmt.println(p.x)
    if true {
        x := 9
        fmt.println(x)
    }
    if true {
        n := Nest{7,Pair{1,2}}
        using n
        using a
        a.x,z = z,a.x
        fmt.println(x)
        fmt.println(n.z)
        x = 3
        fmt.println(n.a.x)
    }
    fmt.println(x)
}
