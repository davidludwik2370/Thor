package main
import _ "core:slice" / reverse
import _ "thor:basic" / print, sum
report :: proc() { a := [3]int{7,9,10}; reverse(a[:]); print(a, sum(a[:])) }
