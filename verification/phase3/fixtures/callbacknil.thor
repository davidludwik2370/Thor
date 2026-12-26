package main
Callback :: fn(int) -> int
apply :: fn(n: int, target: Callback) -> int { target(n) }
main :: proc() {
    cb: Callback = nil
    if apply(4, cb) == 5 { return }
}
