package main
import * "thor:basic"
main :: proc() {
    print("wild", true, 7)
    basic.print(10)
    {
        print := 23
        basic.print("shadow", print)
    }
}
