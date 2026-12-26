#+build !arm32
#+vet no_alloc
package main
@(no_alloc) inc :: proc(n:int) -> int { return n+1 }
main :: proc() {
    if inc(1)!=2 { panic("inc") }
}
