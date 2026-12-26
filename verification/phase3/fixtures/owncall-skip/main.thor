package main
import "core:fmt"
first :: proc() -> int { fmt.println(1); return 1 }
both :: proc() -> ([]int, []int) { fmt.println(2); return make([]int, 1), make([]int, 2) }
last :: proc() -> int { fmt.println(3); return 3 }
main :: proc() {
    _,a~,b~,_ := first(),both(),last()
    a[0] = 7
    fmt.println(a,b)
}
