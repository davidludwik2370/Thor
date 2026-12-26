package main
import "thor:basic"

main :: proc() {
    x: Integer = 123456789012345678901234567890 * 1000000000000000000000
    defer delete(x)
    y := #run Integer(2) ** 100
    defer delete(y)
    basic.print(x, y)
    basic.print(Integer(-7) / 3, Integer(-7) % 3, Integer(7) %% -3)
}
