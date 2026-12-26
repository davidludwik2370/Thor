package main
import "core:fmt"
main :: proc() {
    who ~:= f"member-{3}"
    fmt.println(who in ["member-3","member-5"])
    fmt.println(who in "member-1"..<"member-3")
    fmt.println(who in "member-1"..="member-3")
    fmt.println(who not_in ["member"])
    fmt.println("ab" in "a"..<"abc")
}
