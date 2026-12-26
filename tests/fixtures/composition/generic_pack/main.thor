package main
import "core:fmt"
import ti "thor:intrinsics"

Job :: struct { left, right: int }
calculate :: proc(a, b: $T) -> (right, left: T) {
    return b, a
}

first :: proc(jobs: []$J, callback: $F,
    $Result: typeid = ti.result_type_of(callback(**J{})),
) -> Result {
    return compress_values(callback(**jobs[0]))
}

main :: proc(){
    result := first([]Job{{2, 3}}, calculate)
    fmt.println(result.right, result.left)
}
