package main
import "core:fmt"

THREE :: ONE + 2
ONE :: 1
LETTERS :: "a" * THREE
FIRST :: [1]i8{1}

main :: proc() {
    part :: "xy" * 2
    words :: [LETTERS] ++ [part]
    fmt.println(part)
    fmt.println(THREE * "β")
    fmt.println(len("é" * 3))
    fmt.println(len("\xff" * 2))
    fmt.println(len("\u00ff" * 2))
    fmt.println(`h\i` * 2)
    fmt.println("x" * 0 + "y")
    fmt.println("" * 1000000000 + "z")
    fmt.println(words)
    fmt.println([] ++ [1, 2] ++ [])
    fmt.println(FIRST ++ [2])
    fmt.println([0] ++ FIRST)
    fmt.println([[1, 2]] ++ [[3, 4]])
    fmt.println([3]int{} ++ [2]int{2, 0})
    fmt.println([]int{1} ++ []int{2, 3})
    fmt.println([true] ++ [false])
    fmt.println(len([1] ++ [2]))
    fmt.println(([] ++ []) ++ [3])
    fmt.println([1] ++ ([2] ++ [1]i8{3}))
    fmt.println([1] ++ [2] ++ [1]i8{3})
    selected :: #switch "aa" { case "a": 1; case "a" * 2: 2; case: 3 }
    fmt.println(selected)
}
