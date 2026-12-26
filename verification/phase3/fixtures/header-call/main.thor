package main
import "core:fmt"

pair :: proc()->(int,string){return 1,"one"}
main :: proc() {
    n,s:=pair()
    n,s=switch n{case 1:7,"seven"
    case:unreachable()}
    fmt.println(n,s)
}
