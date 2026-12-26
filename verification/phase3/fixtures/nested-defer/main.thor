package main
import "core:fmt"

main :: proc() {
    emit :: proc(x:int) {fmt.println(x)}
    defer emit(1)
    emit(2)
}
