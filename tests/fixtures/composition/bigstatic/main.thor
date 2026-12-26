package main
import "core:fmt"
A :: Integer(123456789012345678901234567890)
B :: A * 2 + 1
C :: Rational(1,3)
D :: C + 0.25
main :: proc() {
    fmt.println(B,D)
}
