package main
import "core:fmt" / println
calc :: proc(a: int, n: int = 5) -> int { return a*n }
ELEVEN :: #run calc(n=11, a=1)
MULTIPLE :: #run calc(ELEVEN)
main :: proc() { println(ELEVEN, MULTIPLE) }
