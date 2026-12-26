package main
import "core:fmt"

main :: proc() {
    if true { @(unused) scratch:=42;fmt.println(9) }
}
