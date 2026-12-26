package main
import "core:fmt"
put :: proc(source, #mut destination: []int) {
 copy(destination,source)
}
send :: proc(input,output:[]int) {
 put(input,output)
}
main :: proc() {
 a := [5]int{1,2,3,4,5}
 r :> a[:3]
 send(r,a[2:])
 fmt.println(a)
}
