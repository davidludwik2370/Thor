#+build ignore
#+vet no_alloc
package main
extra :: proc() { tmp ~:= make([]int,1); _ = tmp }
