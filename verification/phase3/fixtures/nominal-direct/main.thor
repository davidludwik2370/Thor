package main
import "core:fmt"
import _ "core:time" / Duration, Second, duration_seconds
main :: proc() {
    a := Duration(2)
    fmt.println(duration_seconds(Second), int(a))
}
