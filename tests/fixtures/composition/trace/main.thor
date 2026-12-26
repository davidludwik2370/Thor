package main
import "core:fmt"

emit :: proc(site: int) { fmt.print(site, " ") }
visit :: proc(site, value: int) -> int { emit(site); return value }

trial :: proc(bound, jump, at: int) {
    defer emit(10)
    outer: for i: u8 in 0..<3 {
        defer emit(9)
        for j: u8 in 0..<2 {
            defer emit(8)
            slot := [1]int{0}
            slot[visit(1, 0)] = switch visit(2, int(i)) {
            case < visit(3, bound):   visit(4, 1)
            case < visit(5, bound+1): visit(6, 2)
            case: break
            }
            emit(20 + slot[0])
            if slot[0] == at && j == 0 {
                if jump == 1 { continue outer }
                if jump == 2 { break outer }
                if jump == 3 { return }
            }
        }
    }
    emit(7)
}

main :: proc() {
    for bound in 0..<4 {
        for jump in 0..<4 {
            for at in 0..<3 {
                trial(bound, jump, at)
                fmt.println()
            }
        }
    }
}
