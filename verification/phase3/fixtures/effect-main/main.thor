package main
@(no_alloc)
main :: proc() {
    x := [1,2,3]
    if len(x)!=3 { panic("bad") }
}
