package main
import "core:fmt"
Card :: struct { label: string }
print_item :: proc(card: Card) { fmt.println(card.label) }
main :: proc() {
    card := Card{"old"}
    defer print_item(card)
    card.label = "new"
    fmt.println(card)
}
