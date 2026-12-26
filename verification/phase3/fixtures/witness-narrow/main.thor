package main
import "core:fmt"
is16 :: proc($T:typeid, x:T) -> bool { when T == i16 { return true } else { return false } }
main :: proc() {
    fmt.println(is16(i16,-5),is16(i32,4),is16(int,3))
}
