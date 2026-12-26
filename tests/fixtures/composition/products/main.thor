package main
import "core:fmt"

Amount :: distinct int
Item :: struct { _: bool, amount: Amount }
Row :: struct { items: [2]Item, _: ^int }

pick :: proc() -> int {
    fmt.print(1, " ")
    return 0
}

replace :: proc(rows: ^[1]Row) -> Row {
    fmt.print(2, " ")
    rows^[0].items[0].amount = 40
    return Row{items = {{amount = 2}, {amount = 3}}}
}

main :: proc() {
    rows := [1]Row{{items = {{amount = 5}, {amount = 6}}}}
    rows[pick()] += replace(&rows)
    fmt.println(rows[0].items[0].amount, rows[0].items[1].amount)
}
