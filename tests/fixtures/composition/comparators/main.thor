package main
import "core:fmt"
lower :: proc(data: $T/[]$E, before := proc(i, j:E) -> bool {return i < j}) -> []E {
    if before(data[0], data[1]) {return data}
    return nil
}
higher :: proc(data: $T/[]$E, before := proc(i, j:E) -> bool {return i > j}) -> []E {
    if before(data[0], data[1]) {return data}
    return nil
}
main :: proc() {
    data := []int{3, 4}
    a := lower(data)
    b := higher(data)
    c := lower(data, proc(i, j: int) -> bool {return i > j})
    fmt.println(len(a),len(b),len(c))
}
