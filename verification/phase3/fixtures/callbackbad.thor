package main
Callback :: fn(int) -> int
ordinary :: proc(n: int) -> int { return n }
twice :: fn(x: int) -> int { x * 2 }
apply :: fn(n: int, target: Callback) -> int { target(n) }
main :: proc() {
    f: Callback = twice
    f = ordinary
    if apply(4, f) == 8 { return }
}
