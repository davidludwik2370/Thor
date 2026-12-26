package models

Amount :: int
Reading :: struct { ready: bool, amount: Amount }
Pair :: struct { first, second: Reading }

pick :: fn(use_first: bool, a, b: $T) -> T {
    if use_first { return a }
    b
}

repeat_value :: fn(value: $T, times: int) -> T {
    if times == 0 { return value }
    repeat_value(value, times - 1)
}
