package main

import "core:strings"
import "core:fmt"

Kind :: enum { A, B }
RATES :: [Kind]int{.A=2, .B=7}

sum :: proc(values: []int) -> int {
    LIMIT :: 1_000
    SKIP :: 1
    total := 0
    for &value, index in values {
        if index == SKIP { continue }
        value += index
        total += value
        if total >= LIMIT { return total }
    }
    return total
}

main :: proc() {
    KEY :: Kind.B
    RATE :: RATES[KEY]
    COPY :: RATE
    if COPY != 7 { panic("alias") }
    N :: 3
    values: [N]int
    for i in 0..<N { values[i] = i }
    if sum(values[:]) != 4 { panic("reference") }
    large := []int{1001, 1, 1}
    if sum(large) != 1001 { panic("early") }
    total := 0
    outer: for x, i in values[:] {
        if i == 0 do continue
        N :: 2
        for j in 0..<N {
            if i == 2 do break outer
            total += x + j
        }
    }
    if total != 3 { panic("label") }
    rest := "one two"
    count := 0
    for token in strings.fields_iterator(&rest) {
        if len(token) != 3 { panic("field") }
        count += 1
    }
    fmt.println(COPY, values[2], total, count)
}
