package main
import "thor:basic"

main :: proc() {
    n := Integer(-7)
    defer delete(n)
    basic.print(n & 3, n | 3, n &~ 3, n ~ 3, ~n, n >> 1, n << 1)
    basic.print(n %% 3, n % -3, n %% -3, Integer(2) ** 3 ** 2)
    r := Rational(-7, 2)
    defer delete(r)
    basic.print(r % 2, r %% 2, r ** 0, r ** -1)
}
