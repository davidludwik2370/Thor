"""Compare the opt-in shared runtime to independent reference and guard state."""

import unittest

from tests import test_project_build_contracts as builds


# Every length-five trace of two read slots, a writer, and a final release.
# The expected state never depends on the observed result of an acquisition.
HISTORIES = """package main
import "thor:shared"

main :: proc() {
    for trace in 0..<16807 {
        owner := shared.create(42)
        weak := shared.downgrade(owner)
        readers: [2]shared.Handle(int, .Read)
        writer: shared.Handle(int, .Write)
        reading: [2]bool
        writing := false
        live := true
        events := trace
        for step in 0..<5 {
            op := events % 7
            events /= 7
            switch op {
            case 0, 1:
                next := shared.try_read(owner)
                allowed := live && !writing
                if shared.valid(next) != allowed { panic("read acquisition") }
                if reading[op] { shared.release(next) }
                else { readers[op] = next; reading[op] = allowed }
            case 2, 3:
                shared.release(readers[op-2])
                reading[op-2] = false
            case 4:
                next := shared.try_write(owner)
                allowed := live && !writing && !reading[0] && !reading[1]
                if shared.valid(next) != allowed { panic("write acquisition") }
                if writing { shared.release(next) }
                else { writer = next; writing = allowed }
            case 5:
                shared.release(writer)
                writing = false
            case 6:
                shared.release(owner)
                live = false
            }
            for guard, i in readers {
                if shared.valid(guard) != reading[i] { panic("reader lost or revived") }
                if reading[i] && shared.get(guard) != 42 { panic("reader lost payload") }
            }
            if shared.valid(writer) != writing { panic("writer lost or revived") }
            if writing && shared.get(writer) != 42 { panic("writer lost payload") }
            if shared.valid(owner) != live { panic("strong ticket lifetime") }
            tmp := shared.upgrade(weak)
            if shared.valid(tmp) != live { panic("resurrection or early expiry") }
            shared.release(tmp)
        }
        shared.release(owner)
        shared.release(weak)
        shared.release(writer)
        for guard in readers { shared.release(guard) }
    }
}
"""


class SharedOwnership(unittest.TestCase):
    setUpClass = classmethod(builds.BuildContracts.setUpClass.__func__)
    setUp = builds.BuildContracts.setUp
    invoke = builds.BuildContracts.invoke
    verify = builds.BuildContracts.verify

    def test_all_five_operation_histories(self):
        for options in ([], ['-disable-assert'], builds.base.UNCHECKED):
            with self.subTest(options=options):
                self.verify(HISTORIES, command='run', flags=options)
