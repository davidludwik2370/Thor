package main
import "core:fmt"
main :: proc() {
    fmt.println(f"{Integer(1023):.2M} {Integer(1048575):.0m} {Integer(-1):#m}")
    fmt.println(f"{Integer(999999):.4g} {Rational(1, 3):.4g} {Integer(5):^7.2f}")
}
