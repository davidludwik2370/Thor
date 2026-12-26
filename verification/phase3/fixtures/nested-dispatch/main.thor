package main
import "core:fmt"
helper :: proc() -> int {return 7}
packageUse :: proc() -> int {return helper()}
main :: proc() {
    helper :: proc() -> int {return 8}
    inside :: proc() -> int {return helper()}
    fmt.println(packageUse(),inside(),helper())
}
