package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
ret :: fn(v:Length)->Meter {return v+1}
main :: proc() {
    v := #run ret(3)
    fmt.println(v,type_of(v)==Meter)
}
