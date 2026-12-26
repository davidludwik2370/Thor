package main
import "core:fmt"
grade :: fn(x:int)->int {
    switch x {
    case < 10: 0
    case < 20: 1
    case: 2
    }
}
main :: proc(){
    n:=12
    fmt.println(grade(n))
}
