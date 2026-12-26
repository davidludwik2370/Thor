package main
import "core:fmt"
Plain :: struct { a:u8, b:i64, c:i16 }
Aligned :: struct #align(16) { x:int }
Packed :: struct #packed { a:u8, b:i64, c:i16 }
Choice :: struct #raw_union { a:u8, b:i64, c:i16 }
Flags :: bit_field u16 { a: u16 | 2, b: u16 | 14 }
main :: proc(){
 fmt.println(size_of(Plain),size_of(Aligned),size_of(Packed),size_of(Choice),size_of(Flags))
}
