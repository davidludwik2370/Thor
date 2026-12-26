package main
import "core:fmt"
double :: fn(x:int) -> int { x*2 }
N :: #run double(3)
main :: proc() {
    short: [N-4]int = [N-4]int{1,2}
    fmt.println(short)
    longer: [2*N]int
    fmt.println(len(longer))
}
