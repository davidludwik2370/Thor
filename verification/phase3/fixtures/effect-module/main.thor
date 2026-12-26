#+vet no_alloc
package main
inc :: proc(n:int) -> int { return n+1 }
main :: proc() {
    if inc(7)!=8 { panic("inc") }
}
