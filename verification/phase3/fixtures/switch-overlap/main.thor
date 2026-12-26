package main
import "core:fmt"
main :: proc() {
    for n in [1, 2, 3, 4, 5] {
        switch n {
        case 1..=3: fmt.println(11)
        case 2: fmt.println(22)
        case 4..<5: fmt.println(44)
        case 5: fmt.println(55)
        }
    }
    switch 3 {
    case 4..<2: fmt.println(0)
    case 3: fmt.println(3)
    }
}
