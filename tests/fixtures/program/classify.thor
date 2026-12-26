package main

classify :: fn(x: int) -> int {
    switch x {
    case < 10: 1
    case < 20: 2
    case: 3
    }
}

main :: proc() {
    result := classify(15)
    assert(result == 2)
}
