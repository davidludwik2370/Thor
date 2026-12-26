package main
import "core:fmt"

main :: proc() {
    s:="unchanged"
    n:=9
    s,_=switch n{case 8:"n",f"xx {2}"
    case:break}
    fmt.println(s)
}
