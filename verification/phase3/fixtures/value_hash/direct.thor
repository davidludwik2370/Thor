package main
import "thor:basic"
import hashing "thor:hash"

main :: proc() {
    a := hashing.hash("Thor", .FNV64a, 19)
    b, err := hashing.try_hash("Thor", .FNV64a, 19)
    basic.print(a, b, err == .None)
}
