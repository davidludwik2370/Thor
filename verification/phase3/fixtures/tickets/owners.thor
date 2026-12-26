package main
import "core:fmt"
import "thor:shared"
main :: proc() {
    owner := shared.create(7)
    alias := owner
    weak := shared.downgrade(owner)
    defer shared.release(weak)
    retained := shared.retain(owner)
    shared.release(alias)
    fmt.println(shared.valid(owner))
    writer := shared.try_write(retained)
    blocked := shared.try_read(retained)
    fmt.println(shared.valid(blocked))
    shared.release(blocked)
    shared.set(writer, 42)
    shared.release(writer)
    reader := shared.try_read(retained)
    defer shared.release(reader)
    shared.release(retained)
    fmt.println(shared.valid(weak))
    revived := shared.upgrade(weak)
    fmt.println(shared.valid(revived))
    shared.release(revived)
    fmt.println(shared.get(reader))
}
