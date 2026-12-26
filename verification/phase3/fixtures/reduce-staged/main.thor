package main
import "core:fmt"

main :: proc() {
    fmt.println(#run max(5, ..[]int{7,6}))
}
