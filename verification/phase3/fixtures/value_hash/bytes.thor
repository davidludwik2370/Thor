package main
import "thor:basic"

main :: proc() {
    value := basic.hash([]u8{0, 1, 255}, algorithm=.FNV64a)
    basic.print(value, basic.hash("\x00\x01\xff", algorithm=.FNV64a))
    basic.print(basic.hash("ÿ", algorithm=.FNV64a), basic.hash("\xff", algorithm=.FNV64a))
}
