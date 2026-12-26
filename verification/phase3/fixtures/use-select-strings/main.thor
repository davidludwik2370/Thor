package main
import "core:fmt" / println
import _ "core:strings" / has_prefix
main :: proc() {
    x ~:= f"total {3}"
    println(has_prefix(x,"total"), has_prefix(x,""), has_prefix("Th","Thor"))
}
