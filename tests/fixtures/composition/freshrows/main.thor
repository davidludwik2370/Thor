package main
import "core:fmt"
values :: proc(x:int) -> []int {
    row := make([]int,2)
    row[0]=x
    row[1]=x+1
    return row
}
main :: proc(){
    a := #run values(7)
    defer delete(a)
    b := #run values(7)
    defer delete(b)
    a[1] = 9
    fmt.println(a[1],b[1])}
