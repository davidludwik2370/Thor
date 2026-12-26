package main
import "core:fmt" / println
main :: proc() {
    println("before")
    {
        println := "nested"
        defer fmt.println("closing", println)
        fmt.println(println)
    }
    println("after")
}
