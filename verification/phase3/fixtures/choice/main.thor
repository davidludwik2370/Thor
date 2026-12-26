package main

import "core:fmt"

LEVEL :: 12
OFFSET :: #switch LEVEL {
case < 0, 1..<10: missing_constant
case <= 12: 3
case: 5
}

when LEVEL > 5 {
    bump :: fn(x: int) -> int { x + OFFSET }
} else {
    bump :: fn(x: int) -> int { undefined_call(x) }
}

main :: proc() {
    SELECTED :: LEVEL == 12
    value :> 2
    result := #switch {
    case !SELECTED: unknown(3)
    case SELECTED: #run bump(10)
    case: missing_result
    }
    when SELECTED {
        fmt.println(result)
    } else {
        missing_stmt()
    }
    #switch LEVEL {
    case < 5: result = #run bump(value)
    case 11, 12: result = result + value
    case: missing_stmt()
    }
    fmt.println(result)
}
