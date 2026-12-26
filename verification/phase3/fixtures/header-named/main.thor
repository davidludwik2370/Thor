package main
import "core:fmt"

pair :: proc()->(n:int,s:string){n=3; s="three";return}
main :: proc() {
    n,s:=pair()
    fmt.println(n,s)
}
