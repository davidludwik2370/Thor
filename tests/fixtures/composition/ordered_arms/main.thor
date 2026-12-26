package main

import "core:fmt"

bucket :: fn(x: int) -> string {
    return switch x {
    case > 7: f"high"
    case >= 2: f"middle"
    case: f"low"
    }
}

WORD :: #switch 4 {
case > 5: "above"
case <= 4: "in"
case: "gap"
}

main :: proc() {
    for item in [-2, 2, 7, 8] {
        text ~:= bucket(item)
        fmt.println(item, text)
        switch item {
        case 2..<7, > 7: fmt.println(WORD)
        case: fmt.println("out")
        }
    }
}
