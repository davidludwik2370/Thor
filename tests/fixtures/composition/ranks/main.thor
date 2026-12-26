package main
import "core:fmt"
native :: proc(x:int)->int{return 1}
short :: proc(x:i8)->int{return 2}
natural :: proc(x:u8)->int{return 3}
generic :: proc(x:$T)->int{return 4}
default_size :: proc{short,native}
bounded :: proc{natural,short}
polymorphic :: proc{generic,native}
main :: proc(){
    n := 7
    fmt.println(default_size(7),bounded(200),bounded(-1),polymorphic(n))
}
