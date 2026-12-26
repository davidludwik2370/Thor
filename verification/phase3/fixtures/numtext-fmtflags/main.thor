package main
import "core:fmt"
main :: proc() {
    a := Rational(2, 1)
    defer delete(a)
    fmt.println(f"[{a:#.0f}] [{a:#.4g}] [{a:#.0e}] [{a:+07s}] [{a:+06v}]")
    fmt.println(f"{Rational(-1, 10000):.1f} {Integer(0):.0d} {Integer(0):.0g}")
}
