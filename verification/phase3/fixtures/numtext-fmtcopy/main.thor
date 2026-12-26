package main
import "core:fmt"
main :: proc() {
    Box :: struct { amount: Rational }
    row := Box{Rational(22, 7)}
    text ~:= f"{row.amount:.6g} ({row.amount.numerator}/{row.amount.denominator})"
    delete(row.amount)
    fmt.println(text)
}
