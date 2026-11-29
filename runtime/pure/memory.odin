// Compiler-owned allocation arithmetic. These guards remain active when
// assertions and native bounds checks are disabled.
package thor_pure

import "base:runtime"
import "base:intrinsics"
import "thor:typeinfo"
import "thor:allocsize"

checked_count :: allocsize.checked_count
check_append_extent :: allocsize.check_append_extent

checked_callback :: #force_inline proc(callback: $F, loc := #caller_location) -> F {
    if callback == nil {panic("Cannot call a nil fn callback", loc)}
    return callback
}

checked_make :: proc{
    checked_make_slice, checked_make_dynamic, checked_make_dynamic_len, checked_make_dynamic_len_cap,
    checked_make_soa_slice, runtime.make_soa_dynamic_array, checked_make_soa_dynamic_len, checked_make_soa_dynamic_len_cap,
}

// The native SOA allocator aligns each column independently. Checking just
// the final byte count would allow an earlier multiply or align to overflow.
checked_soa_size :: proc(s:typeinfo.Type_Info_Struct, count:int)->int {
    if count<0 {panic("Pure allocation size overflow")}
    total:=0
    alignment:=s.soa_base_type.align
    for column in 0..<typeinfo.soa_columns(s) {
        elem:=runtime.type_info_base(s.types[column]).variant.(typeinfo.Type_Info_Multi_Pointer).elem
        if elem.size!=0 && count>(max(int)-total)/elem.size {panic("Pure allocation size overflow")}
        total+=count*elem.size
        if total>max(int)-(alignment-1) {panic("Pure allocation size overflow")}
        total=runtime.align_forward_int(total,alignment)
    }
    return total
}

checked_make_soa_slice :: #force_inline proc($T:typeid/#soa[]$E, #any_int length:int, loc:=#caller_location)->(array:T,err:runtime.Allocator_Error) #optional_allocator_error {
    // The native SOA slice constructor returns an empty slice for nonpositive length.
    if length>0 {_=checked_soa_size(runtime.type_info_base(type_info_of(T)).variant.(typeinfo.Type_Info_Struct),length)}
    return runtime.make_soa_slice(T,length,loc=loc)
}

checked_make_soa_dynamic_len :: #force_inline proc($T:typeid/#soa[dynamic]$E, #any_int length:int, loc:=#caller_location)->(array:T,err:runtime.Allocator_Error) #optional_allocator_error {
    if length<0 {panic("Invalid pure dynamic-array length/capacity")}
    _=checked_soa_size(runtime.type_info_base(type_info_of(T)).variant.(typeinfo.Type_Info_Struct),length)
    return runtime.make_soa_dynamic_array_len(T,length,loc=loc)
}

checked_make_soa_dynamic_len_cap :: #force_inline proc($T:typeid/#soa[dynamic]$E, #any_int length,capacity:int, loc:=#caller_location)->(array:T,err:runtime.Allocator_Error) #optional_allocator_error {
    if length<0 || capacity<length {panic("Invalid pure dynamic-array length/capacity")}
    _=checked_soa_size(runtime.type_info_base(type_info_of(T)).variant.(typeinfo.Type_Info_Struct),capacity)
    return runtime.make_soa_dynamic_array_len_cap(T,length,capacity,loc=loc)
}

checked_make_slice :: #force_inline proc($T:typeid/[]$E, #any_int len:int, loc:=#caller_location)->(res:T,err:runtime.Allocator_Error) #optional_allocator_error {
    checked_count(size_of(E),len)
    return make(T,len,loc=loc)
}
checked_make_dynamic :: #force_inline proc($T:typeid/[dynamic]$E, loc:=#caller_location)->(res:T,err:runtime.Allocator_Error) #optional_allocator_error {
    return make(T,loc=loc)
}
checked_make_dynamic_len :: #force_inline proc($T:typeid/[dynamic]$E, #any_int len:int, loc:=#caller_location)->(res:T,err:runtime.Allocator_Error) #optional_allocator_error {
    checked_count(size_of(E),len)
    return make(T,len,loc=loc)
}
checked_make_dynamic_len_cap :: #force_inline proc($T:typeid/[dynamic]$E, #any_int len,cap:int, loc:=#caller_location)->(res:T,err:runtime.Allocator_Error) #optional_allocator_error {
    checked_count(size_of(E),cap)
    if len<0 || len>cap {panic("Invalid pure dynamic-array length/capacity")}
    return make(T,len,cap,loc=loc)
}

checked_reserve :: #force_inline proc(array:^$T/[dynamic]$E, capacity:int, loc:=#caller_location)->runtime.Allocator_Error {
    if array==nil {return .None}
    if capacity>0 {checked_count(size_of(E),capacity)}
    return reserve(array,capacity,loc=loc)
}
checked_resize :: #force_inline proc(array:^$T/[dynamic]$E, length:int, loc:=#caller_location)->runtime.Allocator_Error {
    if array==nil {return .None}
    if length>0 {checked_count(size_of(E),length)}
    return resize(array,length,loc=loc)
}

checked_append :: proc{
    checked_append_elem, checked_append_elems, checked_append_string,
    runtime.append_fixed_capacity_elem, runtime.append_fixed_capacity_elems, runtime.append_fixed_capacity_string,
}

checked_append_elem :: #force_inline proc(array:^$T/[dynamic]$E, #no_broadcast arg:E, loc:=#caller_location)->(num_appended:int,err:runtime.Allocator_Error) #optional_allocator_error {
    if array==nil {return}
    check_append_extent(size_of(E),len(array),cap(array),1,true)
    return runtime.append_elem(array,arg,loc)
}

checked_append_elems :: #force_inline proc(array:^$T/[dynamic]$E, #no_broadcast args:..E, loc:=#caller_location)->(num_appended:int,err:runtime.Allocator_Error) #optional_allocator_error {
    if array==nil {return}
    check_append_extent(size_of(E),len(array),cap(array),len(args),false)
    return runtime.append_elems(array,..args,loc=loc)
}

checked_append_string :: #force_inline proc(array:^$T/[dynamic]$E/u8, arg:$A/string, loc:=#caller_location)->(num_appended:int,err:runtime.Allocator_Error) #optional_allocator_error {
    if array==nil {return}
    check_append_extent(size_of(E),len(array),cap(array),len(arg),false)
    return runtime.append_elem_string(array,arg,loc)
}

// Native pop uses an assertion as its sole empty-array check. Keep the
// precondition active inside a checked call when assertions are disabled.
checked_pop :: #force_inline proc(array:^$T, loc:=#caller_location)->intrinsics.type_elem_type(T) {
    if array==nil || len(array)==0 {panic("Cannot pop an empty array", loc)}
    return pop(array, loc=loc)
}

checked_pop_front :: #force_inline proc(array:^$T, loc:=#caller_location)->intrinsics.type_elem_type(T) {
    if array==nil || len(array)==0 {panic("Cannot pop an empty array", loc)}
    return pop_front(array, loc=loc)
}
