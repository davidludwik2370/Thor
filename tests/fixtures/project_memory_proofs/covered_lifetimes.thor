package main
import pool "core:mem/virtual"
import "core:unicode/utf8"
inspect :: proc() {
    scratch: pool.Arena
    pool.arena_init_growing(&scratch) or_panic
    defer pool.arena_destroy(&scratch)
    context.allocator = pool.arena_allocator(&scratch)
    bands := make([][]rune, 3)
    for &band, i in bands {
        band = make([]rune, i+1)
        for &v in band { v = 'X' }
    }
    pending: [dynamic]int
    for _, k in bands[-1] { append(&pending, k) }
    for v in pending { _ = v+1 }
    delete(pending)
    for band in bands {
        @(unused) label := utf8.runes_to_string(band) or_panic
    }
}
main :: proc() { inspect() }
