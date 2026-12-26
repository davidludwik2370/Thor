package main
import "core:fmt"

echo :: proc(s: string) -> string {
    fmt.println(len(s))
    return s
}

main :: proc() {
    word :: "ab"
    n :: 1 + 2
    fmt.println(echo(word * n))
    fmt.println(2 * ("θ" + "!"))
    fmt.println("ab" * 0)
    fmt.println(["A", "B"] ++ ["C"])
    fmt.println([2]string{"a\nb", "\t\"\\"})
    fmt.println([2]string{"β", "λ"})
    fmt.println(len("β"))
    fmt.println([2]string{})
    fmt.println(echo("x") == "x")
}
