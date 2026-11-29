// Arithmetic used by compiler-generated collection construction and pure calls.
package thor_allocsize

import "base:runtime"

checked_count :: #force_inline proc(element_size, count: int) {
    if count < 0 || count > max(int)/max(1, element_size) {
        panic("Pure allocation size overflow")
    }
}

// Mirror the native single-element and variadic growth formulas before
// multiplying by element size. A zero-sized element still increases length.
check_append_extent :: #force_inline proc(element_size, length, capacity, amount: int, single: bool) {
    limit := max(int)/max(1, element_size)
    if amount < 0 || length > limit-amount {panic("Pure append size overflow")}
    if element_size == 0 || length+amount <= capacity {return}
    if single {
        if capacity > limit/2 || runtime.DEFAULT_DYNAMIC_ARRAY_CAPACITY > limit {panic("Pure append capacity overflow")}
    } else {
        extra := max(runtime.DEFAULT_DYNAMIC_ARRAY_CAPACITY, amount)
        if extra > limit || capacity > (limit-extra)/2 {panic("Pure append capacity overflow")}
    }
}
