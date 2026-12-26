package main
import "core:fmt" / println
import str "core:strings" / has_suffix
main :: proc() {
    println(str.has_prefix("é😀","é"), has_suffix("é😀","😀"), has_suffix("","a"))
    {
        println := 7
        fmt.println(println)
    }
}
