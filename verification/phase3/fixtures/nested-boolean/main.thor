package main
import "core:fmt"
word :: proc(x:bool)->int {return int(x)}
main :: proc() {
    fmt.println(word(true),word(false),int(true),int(false))
}
