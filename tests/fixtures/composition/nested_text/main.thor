package main
import "core:fmt"
TITLE :: ("é" * 2 + "-") * 3
MULTI :: 2 * ("a" * 2 + "b" * 3)
SUFFIX :: ("1" + "2") + "3"
main :: proc() {
    fmt.println(TITLE, MULTI, SUFFIX)
    fmt.println(2 * ("a" + 2 * "b"))
    fmt.println(("<" + "empty" * 0 + ">") * 2)
}
