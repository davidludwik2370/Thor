package main
import "core:fmt"
word :: proc($T:typeid, x:bool)->T {return T(x)}
main :: proc() {
    fmt.println(word(int,true),word(int,false))
}
