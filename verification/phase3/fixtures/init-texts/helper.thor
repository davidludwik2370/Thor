package main
import _ "core:strings" / has_prefix
matches :: proc(s: string) -> bool { return has_prefix(s, "de") }
