package main
import clk "core:time"

scale :: proc(value: clk.Duration) -> Span { return value * 3 }
keep :: proc(value: Age) -> Age { return value }
