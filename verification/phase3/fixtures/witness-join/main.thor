package main
import "core:fmt"
combine :: proc($T:typeid, x:T, $Flip:bool) -> T { when T == bool && Flip { return !x } else when T == int && !Flip { return x+1 } else { return x } }
main :: proc() {
    fmt.println(combine(bool,false,true),combine(bool,true,false),combine(int,8,false),combine(int,4,true))
}
