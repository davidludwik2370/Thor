package main
import "core:fmt"
import ti "thor:intrinsics"

Job :: struct { left, right: int }
calculate :: proc(a, b: int) -> (sum, product: int) {
    return a+b, a*b
}

first :: proc(jobs: []$J, callback: $F,
    $Result: typeid = ti.result_type_of(callback(**J{})),
) -> Result {
    return compress_values(callback(**jobs[0]))
}

main :: proc(){
    result := first([]Job{{2, 3}}, calculate)
    fmt.println(result.sum, result.product)
}
