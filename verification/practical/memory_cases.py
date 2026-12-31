"""Small concrete lifetime semantics and finite Thor program families.

Enumerate actual argument values. There are no abstract joins, presumed-live
variables, Thor ASTs, proof inputs or compiler answers in the evaluator.
"""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Outcome:
    value: int = 0
    fault: str = ""
    outstanding: tuple = ()


@dataclass(frozen=True)
class Program:
    family: str
    name: str
    source: str
    paths: tuple
    checked: bool

    @property
    def fault(self):
        return any(path.fault for path in self.paths)


@dataclass(frozen=True)
class View:
    allocation: int
    offset: int = 0


class Memory:
    def __init__(self):
        self.live = {}
        self.serial = 0
        self.slots = {}
        self.fault = ""
        self.value = 0

    def allocate(self, name, contents):
        self.serial += 1
        self.live[self.serial] = tuple(contents)
        self.slots[name] = View(self.serial)

    def bind(self, name, src, offset=0):
        view = self.slots[src]
        self.slots[name] = View(view.allocation, view.offset + offset)

    def delete(self, name):
        view = self.slots[name]
        if view.allocation not in self.live or view.offset:
            self.fault = self.fault or "release"
        else:
            del self.live[view.allocation]

    def read(self, name):
        view = self.slots[name]
        if view.allocation not in self.live:
            self.fault = self.fault or "read"
        else:
            self.value = self.live[view.allocation][view.offset]

    def result(self):
        return Outcome(self.value if not self.fault else 0, self.fault, tuple(self.live))


TYPES = {
    "slot": ("x", "x := a[1:]"),
    "field": ("h.item", "h := Holder{a[1:]}"),
    "row": ("rows[0]", "rows := [1][]int{a[1:]}"),
}
READERS = {
    "index": ("", "{v}[0]"),
    "fn": ("first :: fn(v: []int) -> int { v[0] }", "first({v})"),
    "generic": ("read :: fn(v: []$T) -> T { v[0] }", "read({v})"),
    "forward": (
        """Reader :: fn([]int) -> int
first :: fn(v: []int) -> int { v[0] }
call :: fn(v: []$T, read: fn([]T) -> int) -> int { read(v) }""",
        "call(read=cb, v={v})",
    ),
}
INIT = [
    "a := make([]int, 3)",
    "b := make([]int, 3)",
    "a[1] = 11",
    "a[2] = 12",
    "b[1] = 21",
    "b[2] = 22",
]


def initial():
    h = Memory()
    h.allocate("a", [0, 11, 12])
    h.allocate("b", [0, 21, 22])
    h.bind("x", "a", 1)
    return h


def header(kind, reader):
    defs, _ = READERS[reader]
    return (["Holder :: struct { item: []int }"] if kind == "field" else []) + (
        [defs] if defs else []
    )


def render(family, parts, defs, lines, paths, checked, reader="index"):
    # The checked body has both reachable inputs. For vet each concrete
    # caller gets its own project so that one failure cannot mask another.
    cb = reader == "forward"
    signature = "flag: bool" + (", cb: Reader" if cb else "")
    args = ["true", "false"] if checked else [parts[-1]]
    expressions = ["sample(" + v + (", first" if cb else "") + ")" for v in args]
    code = [
        "package main",
        *defs,
        "sample :: " + ("fn" if checked else "proc") + "(" + signature + ") -> int {",
        *("    " + s for s in lines),
        "}",
        "main :: proc() {",
        *("    _ = " + expr for expr in expressions),
        "}",
    ]
    return Program(
        family, "-".join([family, *parts]), "\n".join(code) + "\n", tuple(paths), checked
    )


def emit(family, parts, defs, lines, paths, reader="index"):
    for arg, path in zip(("true", "false"), paths, strict=True):
        yield render(family, (*parts, "vet", arg), defs, lines, [path], False, reader)
    yield render(family, (*parts, "fn"), defs, lines, paths, True, reader)


def route_path(flag, swap, drop, timing):
    h = initial()
    h.bind("y", "b", 1)
    if flag:
        if swap:
            h.slots["x"], h.slots["y"] = h.slots["y"], h.slots["x"]
        else:
            h.bind("x", "y")
    h.bind("saved", "x")
    h.bind("x", "a" if flag else "b", 1)
    # On the false arm the chosen release is reversed.
    released = drop if flag else opposite(drop)
    other = opposite(released)
    if timing != "late":
        h.delete(released)
    h.read("saved")
    if timing == "late":
        h.delete(released)
    h.delete(other)
    return h.result()


def opposite(k):
    return "b" if k == "a" else "a"


def routes():
    for kind, reader, swap, drop, timing in product(
        TYPES, READERS, (False, True), "ab", ("now", "scope", "late")
    ):
        x, setup = TYPES[kind]
        assignment = f"{x}, y = y, {x}" if swap else f"{x} = y"
        body = [
            *INIT,
            setup,
            "y := b[1:]",
            "if flag { " + assignment + " }",
            "saved := " + x,
            "if flag { " + x + " = a[1:] } else { " + x + " = b[1:] }",
        ]

        def close(k):
            call = "delete(" + k + ")"
            return "{ defer " + call + " }" if timing == "scope" else call

        release = "if flag { " + close(drop) + " } else { " + close(opposite(drop)) + " }"
        if timing != "late":
            body.append(release)
        body.append("n := " + READERS[reader][1].format(v="saved"))
        if timing == "late":
            body.append(release)
        body += [
            "if flag { delete(" + opposite(drop) + ") } else { delete(" + drop + ") }",
            "return n",
        ]
        paths = [route_path(flag, swap, drop, timing) for flag in (True, False)]
        yield from emit(
            "route",
            (kind, reader, "swap" if swap else "copy", drop, timing),
            header(kind, reader),
            body,
            paths,
            reader,
        )


def renewal_path(flag, fresh, keep, release):
    h = initial()
    if not flag:
        h.bind("x", "b", 1)
    h.bind("saved", "x")
    h.delete(release)
    h.allocate(release, [0, 31, 32])
    if fresh:
        h.bind("x", release, 1)
    h.read("saved" if keep else "x")
    h.delete("b")
    h.delete("a")
    return h.result()


def renewals():
    for kind, reader, mode, release in product(TYPES, READERS, ("keep", "replace", "prior"), "ab"):
        x, setup = TYPES[kind]
        fresh, keep = mode != "keep", mode == "prior"
        body = [*INIT, setup, "if !flag { " + x + " = b[1:] }"]
        if keep:
            body.append("saved := " + x)
        body += [
            "delete(" + release + ")",
            release + " = make([]int, 3)",
            release + "[1] = 31",
            release + "[2] = 32",
        ]
        if fresh:
            body.append(x + " = " + release + "[1:]")
        body += [
            "n := " + READERS[reader][1].format(v="saved" if keep else x),
            "delete(b)",
            "delete(a)",
            "return n",
        ]
        paths = [renewal_path(f, fresh, keep, release) for f in (True, False)]
        yield from emit(
            "renew", (kind, reader, mode, release), header(kind, reader), body, paths, reader
        )


def deferred_path(flag, when, choose, slot):
    h = initial()
    h.bind("saved", "x")
    # Defer evaluates its expression at exit. A previously copied header
    # remains distinct from the variable to which it was later assigned.
    pending = [("delete", opposite(choose))]
    if when == "before":
        pending.append(("delete", choose))
    pending.append(("read", slot))
    if flag:
        h.bind("x", "b", 1)
    if when == "after":
        pending.append(("delete", choose))
    if when == "inside":
        h.delete(choose)
    for method, name in reversed(pending):
        getattr(h, method)(name)
    return h.result()


def deferred():
    for kind, reader, when, choose, slot in product(
        TYPES, READERS, ("before", "after", "inside"), "ab", ("x", "saved")
    ):
        x, setup = TYPES[kind]
        lines = [*INIT, setup, "defer delete(" + opposite(choose) + ")"]
        if slot == "saved":
            lines.append("saved := " + x)
        if when == "before":
            lines.append("defer delete(" + choose + ")")
        lines += [
            "defer { n = " + READERS[reader][1].format(v=x if slot == "x" else slot) + " }",
            "if flag { " + x + " = b[1:] }",
        ]
        if when == "after":
            lines.append("defer delete(" + choose + ")")
        if when == "inside":
            lines.append("delete(" + choose + ")")
        lines = ["n := 0", "{", *lines, "}", "return n"]
        paths = [deferred_path(f, when, choose, slot) for f in (True, False)]
        yield from emit(
            "defer", (kind, reader, when, choose, slot), header(kind, reader), lines, paths, reader
        )


# Use separate concrete calls for all Boolean input combinations. In
# particular, an infeasible alternative must never justify an unsafe trace.
PREDICATES = {
    "both": ("p && q", (True, False, False, False)),
    "either": ("p || q", (True, True, True, False)),
    "equal": ("p == q", (True, False, False, True)),
    "opposite": ("p != q", (False, True, True, False)),
    "left": ("p && !q", (False, True, False, False)),
    "right": ("!p && q", (False, False, True, False)),
}


def predicates():
    for (key, (expr, table)), reader, mode, scope, drop in product(
        PREDICATES.items(),
        ("index", "fn"),
        ("if", "switch", "loop", "block"),
        ("direct", "defer"),
        "ab",
    ):
        for (p, q), arm in zip(product(("true", "false"), repeat=2), table, strict=True):
            h = initial()
            if arm:
                h.bind("x", "b", 1)
            h.bind("saved", "x")
            h.delete(drop)
            h.read("saved")
            h.delete(opposite(drop))
            action = {
                "if": "if " + expr + " { x = b[1:] }",
                "switch": "switch { case " + expr + ": x = b[1:] }",
                "loop": "for i in 0..<2 { if i == 0 { continue }; if " + expr + " { x = b[1:] } }",
                "block": "if !(" + expr + ") { x := b[1:]; _ = x[0] } else { x = b[1:] }",
            }[mode]
            cleanup = "delete(" + drop + ")"
            if scope == "defer":
                cleanup = "{ defer " + cleanup + " }"
            lines = [
                "package main",
                *header("slot", reader),
                "sample :: proc(p,q: bool) {",
                *INIT,
                "x := a[1:]",
                action,
                "saved := x",
                cleanup,
                "_ = " + READERS[reader][1].format(v="saved"),
                "delete(" + opposite(drop) + ")",
                "}",
                f"main :: proc() {{ sample({p},{q}) }}",
            ]
            name = "-".join(["predicate", key, reader, mode, scope, drop, p, q])
            yield Program("predicate", name, "\n".join(lines) + "\n", (h.result(),), False)


CALLBACKS = """package main
Node :: struct { value: int }
Op :: proc(n: ^Node)
touch :: proc(n: ^Node) { n.value = 3 }
drop :: proc(n: ^Node) { free(n) }
apply :: proc(cb: Op, n: ^Node) { cb(n) }
main :: proc() {
n := new(Node) or_panic
saved := n
"""


def callbacks():
    # The table and any saved callback are values, while saved and n
    # refer to the same allocation. Include late and early reads of a slot.
    for left, right, edit, take, dispatch, post in product(
        ("touch", "drop"),
        ("touch", "drop"),
        ("clear", "retire", "swap"),
        ("table", "copy", "saved"),
        ("direct", "apply", "defer"),
        ("read", "free"),
    ):
        table = [left, right]
        h = Memory()
        h.allocate("n", [0])
        h.bind("saved", "n")
        lines = [CALLBACKS.rstrip(), f"t := [2]Op{{{left}, {right}}}"]
        if take == "copy":
            lines.append("snapshot := t")
        if take == "saved":
            lines.append("cb := t[0]")
        if edit == "swap":
            lines.append("t[0], t[1] = t[1], t[0]")
            table.reverse()
        else:
            table[0] = "touch" if edit == "clear" else "drop"
            lines.append("t[0] = " + table[0])
        operand = {"table": "t[0]", "copy": "snapshot[0]", "saved": "cb"}[take]
        selected = table[0] if take == "table" else left
        if dispatch == "defer":
            lines.extend(["{", "defer " + operand + "(n)", "t[0] = " + right, "}"])
            if take == "table":
                selected = right
        else:
            lines.append("apply(" + operand + ",n)" if dispatch == "apply" else operand + "(n)")
        if selected == "drop":
            h.delete("n")
        else:
            h.live[h.slots["n"].allocation] = (3,)
        if post == "read":
            lines.append("_ = saved.value")
            h.read("saved")
        lines.extend(["free(saved)", "}"])
        h.delete("saved")
        name = "-".join(["callbacks", left, right, edit, take, dispatch, post])
        yield Program("callbacks", name, "\n".join(lines) + "\n", (h.result(),), False)


def handoffs():
    """Selecting the view and selecting its cleanup are independent decisions."""
    for reader, cut, until, drop, syntax in product(
        READERS, ("head", "tail"), ("same", "fixed", "inverse"), "ab", ("defer", "eager", "block")
    ):
        # A simple read on a stale allocation and an attempted release twice
        # are separate controls. Every valid path releases exactly two owners.
        paths = []
        offset = int(cut == "tail")
        for flag in (True, False):
            h = initial()
            h.bind("v", "a" if flag else "b", offset)
            h.bind("owner", drop)
            if (until == "inverse" and flag) or (until == "same" and not flag):
                h.bind("owner", opposite(drop))
            h.delete("owner")
            h.read("v")
            h.delete("a" if h.slots["owner"] == h.slots["b"] else "b")
            paths.append(h.result())
        change = {"same": "!flag", "inverse": "flag", "fixed": ""}[until]
        view = "[1:]" if offset else ""
        setup = [*INIT, "v := b" + view, "if flag { v = a" + view + " }"]
        setup.extend(["{", "owner := " + drop])
        if syntax == "defer":
            setup.append("defer delete(owner)")
        if syntax == "block":
            setup.append("defer { delete(owner) }")
        if change:
            setup.append("if " + change + " { owner = " + opposite(drop) + " }")
        if syntax == "eager":
            setup.append("delete(owner)")
        setup += ["}", "n := " + READERS[reader][1].format(v="v")]
        if change:
            setup.append(
                "if " + change + " { delete(" + drop + ") } else { delete(" + opposite(drop) + ") }"
            )
        else:
            setup.append("delete(" + opposite(drop) + ")")
        setup.append("return n")
        yield from emit(
            "handoff",
            (reader, cut, until, drop, syntax),
            header("slot", reader),
            setup,
            paths,
            reader,
        )


def positive_batch(group, *, staged=False, deferred_procs=False, procedure_families=("defer",),
                   checked_procs=False):
    """Check both fn inputs or the single selected caller of an allowed procedure."""
    if (deferred_procs or checked_procs) and staged:
        raise ValueError("only checked functions are staged")
    kind = "proc" if deferred_procs or checked_procs else "fn"
    decls = {}
    prefix = None
    bodies = []
    calls = []
    for i, program in enumerate(group):
        if deferred_procs:
            eligible = (
                not program.checked
                and program.family in procedure_families
                and len(program.paths) == 1
            )
        else:
            eligible = program.checked and len(program.paths) == 2
        if not eligible or program.fault:
            raise ValueError("only valid entries for the selected family can be executed")
        preamble, tail = program.source.split(f"sample :: {kind}(", 1)
        fn, main = tail.split("main :: proc() {\n", 1)
        # Multiline helper declarations can contain identical braces and
        # statements. Preserve an identical preamble verbatim. Existing mixed
        # batches share imports and single-line declarations only.
        if i == 0:
            prefix = preamble
        elif prefix != preamble:
            prefix = None
        for line in preamble.splitlines():
            decls[line] = None
        bodies.append(f"sample_{i} :: {kind}(" + fn.rstrip())
        statements = main.splitlines()[:-1]
        for j, (line, path) in enumerate(zip(statements, program.paths, strict=True)):
            if path.outstanding or not line.startswith("    _ = sample("):
                raise ValueError("unexpected generated entry")
            value = line.strip().removeprefix("_ = ").replace("sample(", f"sample_{i}(")
            if staged:
                key = f"R_{i}_{j}"
                bodies.append(f"{key} :: #run {value}")
                value = key
            calls.append(f'    if {value} != {path.value} {{ panic("{program.name}/{j}") }}')
    if prefix is not None:
        decls = prefix.splitlines()
    return "\n".join([*decls, *bodies, "main :: proc() {", *calls, "}", ""])


def cases():
    yield from routes()
    yield from renewals()
    yield from deferred()
    yield from predicates()
    yield from callbacks()
    yield from handoffs()
