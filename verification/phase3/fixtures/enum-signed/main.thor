package main
import "core:fmt"
Mode :: enum i16 {low = -3, first, high = 12, next}
main :: proc() {
    x:=Mode.high
    switch x {case .low..=.first: fmt.println(1)
    case .high..=.next: fmt.println(2)}
}
