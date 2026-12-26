package main
import "core:fmt"
twice :: fn(n: int) -> int { n*2 }
quad :: fn(n: int) -> int { n*4 }
pick :: fn(a: int, f: fn(int) -> int) -> int { f(a) }
main :: proc() {
   v := 4
   g := twice
   for n in 0..<3 {
      fmt.println(pick(v,g))
      if n == 0 { g = quad } else { g = twice }
   }
}
