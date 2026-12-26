package main
import "core:fmt"
import "thor:big"
Amount :: struct { sign: bool, ratio: Rational }
Line :: struct { tag: int, money: Amount, flag: bool }
main :: proc() {
    seed := Rational(9, 10)
    row := Line{money=Amount{true, seed}, tag=4}
    part := row.money.ratio.numerator
    big.set_fraction(&row.money.ratio, 5, 7)
    fmt.println(row.tag, row.money.sign, row.flag, part == 9, row.money.ratio == Rational(5, 7))
    delete(seed)
    delete(part)
    delete(row.money.ratio)
}
