package main
import "core:fmt"

label :: fn(n: int) -> string { return f"n={n}" }
forward :: fn(n: int) -> string { return label(n) }
measure :: fn(s: string) -> int { return len(s) }
identity :: proc(s: string) -> string { return s }
join_sizes :: proc(a: string, b: string) -> int { return len(a) + len(b) }

main :: proc() {
    value ~:> forward(42)
    fmt.println(value)
    fmt.println(measure(f"n={12}"))
    fmt.println(identity(identity(f"n={123}")))
    fmt.println(join_sizes(f"{123}", f"{45}"))
    fmt.println(len(string(f"界{7}")))
    fmt.println(f"{value:q}|{value:.2s}|{value:x}")
    tag :> "A界é🔥"
    fmt.println(f"{tag:q}|{tag:.2X}")
}
