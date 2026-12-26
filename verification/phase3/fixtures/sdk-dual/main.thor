package main
import "thor:basic" / print
import more "thor:basic" / sum
main :: proc() { a := [2]int{1,2}; print(sum(a[:])) }
