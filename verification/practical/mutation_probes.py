"""Independent observations for isolated compiler changes.

Only ordinary, valid programs have runtime expectations. Diagnostic and
verdict cases only go through static analysis.
"""
from . import checks as ch


def run(name, source, *lines, profile="checked"):
    case = ch.Case(name, "mutation", 'package main\nimport "core:fmt"\n' + source, lines)
    return ch.Job(case, "run", profile, "required")


def initial():
    yield run("values", """import ti "thor:intrinsics"
Key :: [1, 2]
Rest :: [7, 4]
both :: proc() -> (low: u8, high: u64) { return 7, 11 }
Pair :: ti.result_type_of(both())
pick :: proc(x: int) -> int {
    return switch x {
    case < 0: -1
    case 1..=3: 9
    case: 0
    }
}
main :: proc() {
    combined :: Key ++ Rest
    fmt.println(combined)
    fmt.println(pick(-1), pick(2), pick(7))
    pair: Pair
    fmt.println(size_of(pair.low), size_of(pair.high))
    values := [7, 2, 9]
    fmt.println(max(**values))
    total := 0
    for v, (i: u8) in values { total += v + int(i) * size_of(i) }
    fmt.println(total)
    squares ~:= [x*x for x in 0..<4 if x%2 == 0]
    fmt.println(squares)
}
""", "[1, 2, 7, 4]", "-1 9 0", "1 8", "9", "21", "[0, 4]")
    yield run("text", """main :: proc() {
    x := 17
    s ~:= f"price={x:+d}!"
    fmt.println(s)
}
""", "price=+17!")
    yield run("lifetime", """import "core:mem"
main :: proc() {
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, context.allocator)
    defer mem.tracking_allocator_destroy(&tracker)
    n := 0
    {
        context.allocator = mem.tracking_allocator(&tracker)
        values ~:= make([]int, 3)
        n = len(values)
    }
    fmt.println(n, len(tracker.allocation_map), len(tracker.bad_free_array))
}
""", "3 0 0")


def extended():
    yield run("endpoints", """pick :: proc(x: int) -> int {
    return switch x {
    case < 0: -1
    case 1..=3: 9
    case: 0
    }
}
main :: proc() {
    fmt.println(pick(0), pick(1), pick(2), pick(3), pick(4))
    total := 0
    for n: i16 in 0..<3 { total += size_of(n) }
    widths ~:= [size_of(x) for x: u8 in 1..<4]
    fmt.println(total, widths)
}
""", "0 9 9 9 0", "6 [1, 1, 1]")
    yield run("caller", """show :: proc(value: int, text :> #caller_expression(value)) {
    fmt.println(value, text)
}
main :: proc() {
    show(3 + 4)
    x := 7
    padded ~:= f"[{x:-4d}][{x:04d}]"
    fmt.println(padded)
}
""", "7 3 + 4", "[7   ][0007]")
    yield run("owners", """import "core:mem"
pair :: proc(allocator := context.allocator) -> ([]int, []int) {
    return make([]int, 1, allocator), make([]int, 2, allocator)
}
length :: proc(s: string) -> int { return len(s) }
main :: proc() {
    tracker: mem.Tracking_Allocator
    mem.tracking_allocator_init(&tracker, context.allocator)
    defer mem.tracking_allocator_destroy(&tracker)
    n := 0
    {
        context.allocator = mem.tracking_allocator(&tracker)
        a~, b~ := pair(allocator=context.allocator)
        n = len(a) + len(b)
    }
    fmt.println(n, len(tracker.allocation_map), len(tracker.bad_free_array))
    {
        context.allocator = mem.tracking_allocator(&tracker)
        n = length(f"value={n}")
    }
    fmt.println(n, len(tracker.allocation_map), len(tracker.bad_free_array))
}
""", "3 0 0", "7 0 0")
    for contracted in (False, True):
        helper = """@(contract={.consume(xs)})
drop :: proc(xs: []int) { delete(xs) }
""" if contracted else ""
        cleanup = "drop(b)" if contracted else "delete(b)"
        text = f"""package main
{helper}main :: proc() {{
    a := make([]int, 2)
    b := make([]int, 2)
    saved := a[:]
    n := 0
    {{
        defer delete(a)
        defer {{ n = saved[0] }}
    }}
    {cleanup}
    _ = n
}}
"""
        name = "contract-exit" if contracted else "plain-exit"
        yield ch.Job(ch.Case(name, "mutation", text, verdict="safe"), "vet", "checked", "required")
        unsafe = text.replace("defer delete(a)\n        defer { n = saved[0] }",
                              "defer { n = saved[0] }\n        defer delete(a)")
        ch.require(unsafe != text, "missing defer pair")
        failure = ch.Error(read_line(unsafe), CONTRACT_ERROR) if contracted else None
        case = ch.Case(name + "-reversed", "mutation", unsafe, error=failure,
                       verdict="" if contracted else "unsafe")
        yield ch.Job(case, "vet", "checked", "required")


CONTRACT_ERROR = ("contract: Cannot verify the caller's ownership in 'main'. This use requires "
                  "a live owner. A previous release or transfer invalidated all aliases of this storage.")


def read_line(text):
    line, = [i for i, s in enumerate(text.splitlines(), 1) if "n = saved[0]" in s]
    return line


def use_after_release(text):
    return {"verdict": "unsafe", "line": read_line(text),
            "message": "Use of allocation 1 after its release."}


# Precise predicted first divergence from the normal observation. A diagnostic
# from a different probe, or an unrelated change to another line, earns no credit.
DIFFERENCES = {
    "exclude-first": ("endpoints", {0: "0 0 9 9 0"}),
    "reverse-parts": ("values", {0: "[7, 4, 1, 2]"}),
    "wrong-extremum": ("values", {3: "2"}),
    "lose-plus": ("text", {0: "price=17!"}),
    "lose-filter": ("values", {5: "[0, 1, 4, 9]"}),
    "lose-argument-text": ("caller", {0: "7 "}),
    "first-output-type": ("values", {2: "1 1"}),
    "index-width": ("values", {4: "30"}),
    "range-width": ("endpoints", {1: "12 [1, 1, 1]"}),
    "first-owner-only": ("owners", {0: "3 1 0", 1: "7 1 0"}),
    "omit-temporary-cleanup": ("owners", {1: "7 1 0"}),
    "exclude-last": ("endpoints", {0: "0 9 9 0 0"}),
    "discard-literal": ("text", {0: "+17"}),
    "collected-width": ("endpoints", {1: "6 [4, 4, 4]"}),
    "wrong-alignment": ("caller", {1: "[   7][0007]"}),
    "omit-zero-padding": ("caller", {1: "[7   ][   7]"}),
}


def witness(name, job):
    case = job.case
    if name == "forward-exit" and case.name == "plain-exit":
        return use_after_release(case.source)
    if name == "forward-contract-exit" and case.name == "contract-exit":
        return {"error": CONTRACT_ERROR, "line": read_line(case.source), "code": None}
    if name in DIFFERENCES:
        target, changes = DIFFERENCES[name]
        if target == case.name:
            lines = list(case.lines)
            for index, text in changes.items():
                lines[index] = text
            return {"output": lines}
    return None
