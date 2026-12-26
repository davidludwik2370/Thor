#+vet no_alloc
package main
main :: proc() {
    if answer() != 8 { panic("wrong answer") }
}
