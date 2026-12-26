package main
import "core:fmt"
width :: fn(size: int) -> int { size + 1 }
OK :: valid(3)
valid :: fn(i: int) -> bool { i>1 }
SIZE :: #run width(2)
main :: proc() {
    when OK {
        data: [SIZE]int
        data[1] = SIZE
        fmt.println(data)
    } else {
        missing()
    }
}
