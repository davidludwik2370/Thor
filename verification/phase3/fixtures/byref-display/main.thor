package main
import "core:fmt"
change :: proc(p: ^int) -> int { p^ = 9; return 3 }
write :: proc(p: ^int) { fmt.println(p^,p^+1,change(p),p^) }
main :: proc() {
    x := 3
    write(&x)
}
