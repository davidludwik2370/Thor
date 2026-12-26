package main
import "core:fmt"
import "core:slice"
main :: proc() {
 a := make([]int,0)
 defer delete(a)
 b ~:> slice.clone(a)
 fmt.println(copy(a,b))
 fmt.println(b)
}
