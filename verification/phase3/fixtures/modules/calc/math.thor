package calc
import other "../leaf"

answer :: fn(x: int) -> int { twice(other.bump(x)) }
twice :: fn(x: int) -> int { x * 2 }
