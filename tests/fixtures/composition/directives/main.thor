#+feature using-stmt
package main

import "core:fmt"

@(unused)
Hidden :: enum { Yes, No }
@(unused) double :: proc(x: int) -> int { return x + x }

main :: proc() {
    N :: 8
    score := 0
    for i in 0..<N {
        if i % 3 == 0 do score = 1
        score += i / 2
    }
    fmt.println(score)
}
