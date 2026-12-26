package main
import "core:fmt"
A :: 2 ** 3
main :: proc(){
 n := 2
 a := 2 ** 3
 b := n ** 2 ** 3
 c := 0 ** 0
 d := 2 ** 3 ** 2
 fmt.println(A,a,b,c,d)
}
