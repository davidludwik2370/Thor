package main
import "core:fmt"
main :: proc() {
    n := 1024
    fmt.println(f"{n:#M} {n:.2f} {n:+.1e} {n:.3g} {n:.0%}")
    fmt.println(f"{1000000:G} {0:#.0f} {65535:#.0e}")
}
