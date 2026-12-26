// Both comments and selection tags precede the package.
#+build darwin, linux, windows // ordinary desktop
#+build !arm32
package main
ANSWER :: twice(9)
twice :: fn(x: int) -> int { x*2 }
