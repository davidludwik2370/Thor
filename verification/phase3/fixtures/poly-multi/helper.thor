package main
same :: fn(a: $T) -> T { a }
navigate :: fn(value: $T, transform: fn(T) -> T) -> T { transform(value) }
