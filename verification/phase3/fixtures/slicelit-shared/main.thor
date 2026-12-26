package main
import "core:fmt"
main :: proc() {
    numbers := []int{8, 3, 5}
    frozen :> numbers
    numbers[1] = 42
    fmt.println(frozen)
    copy(numbers[1:], []int{4, 5})
    fmt.println(frozen)
}
