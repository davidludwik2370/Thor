package main
import _ "thor:basic" / print, sum
import f "core:fmt" / println
main :: proc() {
    data := [4]int{4,3,2,1}
    print(sum(data[:]), sum(data[2:2]))
    f.print("sum=")
    println(sum(data[:3]))
}
