package main
import "core:fmt"
ALIAS :: VALUES
VALUES :: [twice(x) for x in 1..=3]
twice :: fn(x:int)->int { x+x }
main :: proc() { local := ALIAS; local[0] = 10; fmt.println(local, VALUES) }
