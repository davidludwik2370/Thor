"""Bounded concrete executions for composed ownership operations.

The oracle is independent of compiler answers. All allocations here succeed.
Capacity growth takes the permitted moving path, so a saved header cannot be
certified just because the system allocator sometimes grows in place.
"""

from itertools import product

from .memory_cases import Memory, Program, READERS, View


class Heap(Memory):
    def __init__(self):
        super().__init__()
        self.capacity = {}
        self.length = {}

    def buffer(self, name, values, capacity):
        if not 0 < len(values) <= capacity:
            raise ValueError("bad initial extent")
        self.allocate(name, values)
        self.capacity[name] = capacity
        self.length[name] = len(values)

    def grow(self, name, extent, *, reserve=False, fill=0):
        """One resize/reserve, preserving the retained prefix and its aliases if it fits."""
        old = self.slots[name]
        data = self.live[old.allocation]
        size = self.length[name] if reserve else extent
        new = data[: min(self.length[name], size)] + (fill,) * max(0, size - self.length[name])
        if extent > self.capacity[name]:
            self.delete(name)
            self.buffer(name, new, extent)
        else:
            self.length[name] = size
            self.live[old.allocation] = new + data[size:]

    def observe(self, key, offset=0):
        self.bind("observation", key, offset)
        self.read("observation")


def pair():
    h = Heap()
    h.allocate("a", (11, 12, 13))
    h.allocate("b", (21, 22, 23))
    return h


PAIR = [
    "a := make([]int, 3)",
    "b := make([]int, 3)",
    *(f"{name}[{i}] = {base + i}" for name, base in (("a", 11), ("b", 21)) for i in range(3)),
]
HOLDER = "Holder :: struct { item: []int }"
SHAPES = {
    "local": ("x := {}", "x"),
    "field": ("h := Holder{{{}}}", "h.item"),
    "row": ("rows := [1][]int{{{}}}", "rows[0]"),
}


def emitted(family, keys, lines, outcomes, defs=(), modes=("proc", "fn")):
    """One literal argument per procedure. Checked functions quantify over both."""
    name = "-".join(map(str, (family, *keys)))
    pairs = list(zip(("true", "false"), outcomes, strict=True))
    for mode in modes:
        groups = [pairs] if mode == "fn" else [[pair] for pair in pairs]
        for group in groups:
            text = [
                "package main",
                *filter(None, defs),
                f"sample :: {mode}(flag: bool) -> int {{",
                *("    " + s for s in lines),
                "}",
                "main :: proc() {",
                *(f"    _ = sample({arg})" for arg, _ in group),
                "}",
            ]
            suffix = "fn" if mode == "fn" else group[0][0]
            yield Program(
                family,
                name + "-" + suffix,
                "\n".join(text) + "\n",
                tuple(o for _, o in group),
                mode == "fn",
            )


def access(reader, operand):
    if reader == "forward":
        return READERS[reader][1].format(v=operand).replace("cb,", "first,")
    return READERS[reader][1].format(v=operand)


def growth():
    for op, cap, shape, offset, reader, repair in product(
        ("reserve", "resize", "append", "shrink"),
        (3, 8),
        SHAPES,
        (0, 1),
        READERS,
        ("keep", "refresh", "save", "header"),
    ):
        create, place = SHAPES[shape]
        view = f"xs[{offset}:]"
        lines = [
            f"xs := make([dynamic]int, 3, {cap})",
            "xs[0] = 11",
            "xs[1] = 12",
            "xs[2] = 13",
            create.format(view),
        ]
        if repair == "header":
            lines.append("prior := xs")
        if repair == "save":
            lines.append(f"saved := {place}")
        lines.append("if flag {")
        if op == "shrink":
            lines.append("    resize(&xs, 2)")
        lines.append(
            "    "
            + {
                "append": "append(&xs, 14)",
                "resize": "resize(&xs, 4)",
                "reserve": "reserve(&xs, 4)",
                "shrink": "resize(&xs, 4)",
            }[op]
        )
        if repair in ("refresh", "save"):
            lines.append(f"    {place} = {view}")
        lines.append("}")
        if repair == "header":
            lines.append(f"{place} = prior[{offset}:]")
        target = "saved" if repair == "save" else place
        lines.extend([f"n := {access(reader, target)}", "delete(xs)", "return n"])
        paths = []
        for flag in (True, False):
            h = Heap()
            h.buffer("xs", (11, 12, 13), cap)
            h.bind("x", "xs", offset)
            h.bind("prior", "xs")
            h.bind("saved", "x")
            if flag:
                if op == "shrink":
                    h.grow("xs", 2)
                h.grow("xs", 4, reserve=op == "reserve", fill=14 if op == "append" else 0)
                if repair in ("refresh", "save"):
                    h.bind("x", "xs", offset)
            if repair == "header":
                h.bind("x", "prior", offset)
            h.observe("saved" if repair == "save" else "x")
            h.delete("xs")
            paths.append(h.result())
        yield from emitted(
            "growth",
            (op, cap, shape, offset, reader, repair),
            lines,
            paths,
            (HOLDER if shape == "field" else "", READERS[reader][0]),
        )


def nested():
    forms = {
        "flat": ("rows := [2][]int{a,b}", "rows", ""),
        "shared": ("rows := make([][]int, 2)\nrows[0] = a\nrows[1] = b", "rows", ""),
        "array": ("rows := [2]Holder{{a}, {b}}", "rows", ""),
        "record": ("box := Box{{{a}, {b}}}", "box.rows", "Box :: struct { rows: [2]Holder }"),
        "slice": ("rows := make([]Holder, 2)\nrows[0], rows[1] = Holder{a}, Holder{b}", "rows", ""),
    }
    for form, offset, reader, action, select, drop in product(
        forms,
        (0, 1),
        READERS,
        ("replace", "rotate", "subview"),
        ("old", "new", "saved", "other"),
        "ab",
    ):
        setup, root, decl = forms[form]
        lines = [*PAIR, *setup.splitlines(), f"snapshot := {root}"]
        if select == "saved":
            lines.append("prior := snapshot[0].item")
        lines.append("if flag {")
        lines.append(
            "    "
            + {
                "replace": f"{root}[0].item = b",
                "rotate": f"{root}[0], {root}[1] = {root}[1], {root}[0]",
                "subview": f"{root}[0].item = {root}[1].item[1:]",
            }[action]
        )
        lines.append("}")
        slot = {
            "old": "snapshot[0].item",
            "new": f"{root}[0].item",
            "saved": "prior",
            "other": "snapshot[1].item",
        }[select]
        lines.extend([f"x := {slot}[{offset}:]"])
        if form in ("slice", "shared"):
            lines.append("delete(rows)")
        other = "b" if drop == "a" else "a"
        lines.extend(
            [f"delete({drop})", f"n := {access(reader, 'x')}", f"delete({other})", "return n"]
        )
        paths = []
        for flag in (True, False):
            h = pair()
            rows = [h.slots["a"], h.slots["b"]]
            snapshot = rows if form in ("slice", "shared") else list(rows)
            prior = snapshot[0]
            if flag:
                if action == "rotate":
                    rows.reverse()
                elif action == "replace":
                    rows[0] = rows[1]
                else:
                    rows[0] = View(rows[1].allocation, 1)
            h.slots["x"] = {
                "old": snapshot[0],
                "new": rows[0],
                "saved": prior,
                "other": snapshot[1],
            }[select]
            h.delete(drop)
            h.observe("x", offset)
            h.delete(other)
            paths.append(h.result())
        if form in ("flat", "shared"):
            lines = [line.replace(".item", "") for line in lines]
        yield from emitted(
            "nested",
            (form, offset, reader, action, select, drop),
            lines,
            paths,
            (HOLDER if form not in ("flat", "shared") else "", decl, READERS[reader][0]),
        )


def loops():
    for count, action, shape, reader, drop, use_saved in product(
        (0, 1, 2, 3), ("skip", "break", "defer", "swap"), SHAPES, READERS, "ab", (False, True)
    ):
        create, x = SHAPES[shape]
        lines = [*PAIR, create.format("a[1:]"), "y := b[1:]"]
        if use_saved:
            lines.append(f"saved := {x}")
        lines.extend([f"limit := {count}", "for i in 0..<limit {"])
        if action in ("skip", "break"):
            lines.append(
                "    if flag && i == 0 { " + ("continue" if action == "skip" else "break") + " }"
            )
        else:
            lines.append("    if !flag && i == 1 { continue }")
        if action == "defer":
            lines.append(f"    defer {{ {x}, y = y, {x} }}")
        else:
            lines.append(f"    {x}, y = y, {x}")
        lines.extend(
            [
                "}",
                f"delete({drop})",
                f"n := {access(reader, 'saved' if use_saved else x)}",
                "delete(" + ("a" if drop == "b" else "b") + ")",
                "return n",
            ]
        )
        paths = []
        for flag in (True, False):
            h = pair()
            h.bind("x", "a", 1)
            h.bind("y", "b", 1)
            h.bind("saved", "x")
            swaps = count
            if flag and action in ("skip", "break"):
                swaps = 0 if action == "break" else max(0, count - 1)
            if not flag and action in ("defer", "swap") and count > 1:
                swaps -= 1
            if swaps % 2:
                h.slots["x"] = h.slots["y"]
            h.delete(drop)
            h.observe("saved" if use_saved else "x")
            h.delete("a" if drop == "b" else "b")
            paths.append(h.result())
        yield from emitted(
            "loops",
            (count, action, shape, reader, drop, use_saved),
            lines,
            paths,
            (HOLDER if shape == "field" else "", READERS[reader][0]),
        )


def round_one():
    yield from growth()
    yield from nested()
    yield from loops()


def compositions():
    """Two distinct returned allocations. Transferring through a helper never clones."""
    for factory, through, reader, shape, offset, order, drop in product(
        ("tuple", "named", "generic", "callback"),
        (False, True),
        READERS,
        SHAPES,
        (0, 1),
        ("fixed", "conditional"),
        "ab",
    ):
        defs = []
        if factory in ("tuple", "named"):
            sig = "(left,right: []int)" if factory == "named" else "([]int,[]int)"
            result = "left,right = u,v; return" if factory == "named" else "return u,v"
            defs.append(
                f"both :: fn() -> {sig} {{ u:=make([]int,2); v:=make([]int,2); u[0]=11; u[1]=12; v[0]=21; v[1]=22; {result} }}"
            )
            if through:
                defs.append(
                    "pass_pair :: fn() -> ([]int,[]int) { first_row,second_row:=both(); return first_row,second_row }"
                )
            lines = ["a,b := " + ("pass_pair()" if through else "both()")]
        else:
            defs.append(
                "create_row :: fn(v:$T) -> []T { dst:=make([]T,2); dst[0]=v; dst[1]=v+1; return dst }"
            )
            expr = "create_row(int({}))"
            if factory == "callback":
                defs.extend(
                    [
                        "int_row :: fn(v:int) -> []int { create_row(v) }",
                        "with_factory :: fn(v:int, cb:fn(int)->[]int) -> []int { cb(v) }",
                    ]
                )
                expr = "with_factory({}, int_row)"
            if through:
                defs.append(
                    "pass_row :: fn(v:int) -> []int { row:=" + expr.format("v") + "; return row }"
                )
                expr = "pass_row({})"
            lines = ["a := " + expr.format(11), "b := " + expr.format(21)]
        create, x = SHAPES[shape]
        lines.extend([create.format(f"a[{offset}:]"), f"if flag {{ {x} = b[{offset}:] }}"])
        if order == "conditional":
            lines.append("if flag { a,b = b,a }")
        lines.extend(
            [
                f"delete({drop})",
                f"n := {access(reader, x)}",
                "delete(" + ("a" if drop == "b" else "b") + ")",
                "return n",
            ]
        )
        paths = []
        for flag in (True, False):
            h = Heap()
            for name, v in (("a", 11), ("b", 21)):
                h.allocate(name, (v, v + 1))
            h.bind("x", "b" if flag else "a", offset)
            if flag and order == "conditional":
                h.slots["a"], h.slots["b"] = h.slots["b"], h.slots["a"]
            h.delete(drop)
            h.observe("x")
            h.delete("a" if drop == "b" else "b")
            paths.append(h.result())
        yield from emitted(
            "compose",
            (factory, through, reader, shape, offset, order, drop),
            lines,
            paths,
            [*defs, HOLDER if shape == "field" else "", READERS[reader][0]],
        )


def returns():
    """Each normal/early exit runs the defers that it actually registered."""
    for shape, reader, drop, flip, control, timing in product(
        SHAPES,
        READERS,
        "ab",
        (False, True),
        ("early", "switch", "block", "continue"),
        ("read-first", "delete-first", "eager", "saved"),
    ):
        create, x = SHAPES[shape]
        lines = [*PAIR, create.format("a[1:]"), "n := 0"]
        if timing == "saved":
            lines.append(f"saved := {x}")
        operand = access(reader, "saved" if timing == "saved" else x)
        other = "b" if drop == "a" else "a"
        cleanup = f"defer delete({drop})"
        observe = f"defer {{ n = {operand} }}"
        actions = [cleanup, observe] if timing == "read-first" else [observe, cleanup]
        if timing == "eager":
            actions = [cleanup]
        lines.append(f"defer delete({other})")
        if control == "continue":
            lines.append("for i in 0..<1 {")
        elif control == "early":
            lines.append("if flag {")
        elif control == "switch":
            lines.extend(["switch {", "case flag:"])
        else:
            lines.append("{")
        lines.extend(actions)
        assign = f"{x} = b[1:]"
        if control in ("early", "switch"):
            if not flip:
                lines.append(assign)
            lines.append("return " + (operand if timing == "eager" else "n"))
            lines.append("case:" if control == "switch" else "}")
            lines.extend(actions)
            if flip:
                lines.append(assign)
            lines.append("return " + (operand if timing == "eager" else "n"))
            if control == "switch":
                lines.append("}")
        else:
            lines.append("if " + ("!" if flip else "") + "flag { " + assign + " }")
            if timing == "eager":
                lines.append("n = " + operand)
            if control == "continue":
                lines.append("continue")
            lines.extend(["}", "return n"])
        paths = []
        for flag in (True, False):
            h = pair()
            h.bind("x", "b" if flag != flip else "a", 1)
            h.bind("saved", "a", 1)
            late = timing in ("delete-first", "saved")
            if late:
                h.delete(drop)
            h.observe("saved" if timing == "saved" else "x")
            if not late:
                h.delete(drop)
            h.delete(other)
            # An explicit return of the scalar is evaluated before defers.
            if control in ("early", "switch") and timing != "eager":
                h.value = 0
            paths.append(h.result())
        yield from emitted(
            "exits",
            (shape, reader, drop, flip, control, timing),
            lines,
            paths,
            (HOLDER if shape == "field" else "", READERS[reader][0]),
        )


def specialties():
    """Change entry type, call order and whether a callback is selected indirectly."""
    for typ, order, cb, release, flag_read, offset, holder in product(
        ("int", "u8", "i32", "u16"),
        ("first", "last"),
        ("alias", "direct", "forward"),
        ("a", "b", "late"),
        ("left", "right"),
        (0, 1),
        (False, True),
    ):
        defs = [
            "inspect :: fn(v:[]$T) -> int { int(v[0]) }",
            "via :: fn(v:[]$T, f:fn([]T)->int) -> int { f(v) }",
        ]
        if holder:
            defs.append("Cell :: struct { part: []" + typ + " }")
        lines = [
            f"a := make([]{typ}, 2)",
            f"b := make([]{typ}, 2)",
            "a[0]=11",
            "a[1]=12",
            "b[0]=21",
            "b[1]=22",
            "extra := make([]" + ("int" if typ != "int" else "u8") + ",1)",
            "extra[0]=17",
        ]
        lines.append(("h := Cell{a[" + str(offset) + ":]}" if holder else f"x := a[{offset}:]"))
        slot = "h.part" if holder else "x"
        lines.append(
            "if " + ("!" if flag_read == "left" else "") + f"flag {{ {slot} = b[{offset}:] }}"
        )
        if cb != "direct":
            defs.append("concrete :: fn(v:[]" + typ + ") -> int { inspect(v) }")
            lines.append("reader : fn([]" + typ + ")->int = concrete")
        if order == "first":
            lines.append("extra_value := inspect(extra)")
        if release != "late":
            lines.append("delete(" + release + ")")
        expr = {
            "direct": f"inspect({slot})",
            "alias": f"reader({slot})",
            "forward": f"via({slot},reader)",
        }[cb]
        lines.append("n := " + expr)
        if order == "last":
            lines.append("extra_value := inspect(extra)")
        other = "b" if release == "a" else "a"
        if release == "late":
            lines.append("delete(b)")
        lines.extend(["delete(extra)", f"delete({other})", "return n+extra_value"])
        paths = []
        for flag in (True, False):
            h = Heap()
            h.allocate("a", (11, 12))
            h.allocate("b", (21, 22))
            h.allocate("extra", (17,))
            h.bind("x", "a" if (flag_read == "left") == flag else "b", offset)
            if order == "first":
                h.observe("extra")
                v = h.value
            if release != "late":
                h.delete(release)
            h.observe("x")
            if order == "last":
                v = h.value
                h.observe("extra")
            h.value += v
            if release == "late":
                h.delete("b")
            h.delete(other)
            h.delete("extra")
            paths.append(h.result())
        yield from emitted(
            "specialize", (typ, order, cb, release, flag_read, offset, holder), lines, paths, defs
        )


def round_two():
    yield from compositions()
    yield from returns()
    yield from specialties()


def maps():
    """The map owns its slots. A copied slice still names the original payload."""
    for key, edit, source, reader, offset, drop in product(
        (7, -2),
        ("replace", "remove", "clear", "other"),
        ("before", "after", "alias"),
        READERS,
        (0, 1),
        "ab",
    ):
        other = "b" if drop == "a" else "a"
        lines = [*PAIR, "m := make(map[int][]int)", f"m[{key}] = a"]
        if source == "before":
            lines.append(f"prior := m[{key}]")
        lines.append("if flag {")
        for action in {
            "replace": [f"m[{key}] = b"],
            "remove": [f"delete_key(&m, {key})", f"m[{key}] = b"],
            "clear": ["clear(&m)", f"m[{key}] = b"],
            "other": [f"m[{key + 1}] = b"],
        }[edit]:
            lines.append("    " + action)
        lines.append("}")
        if source == "after":
            lines.append(f"prior := m[{key}]")
        elif source == "alias":
            lines.extend(["alias := m", f"prior := alias[{key}]"])
        lines.extend(
            [
                f"x := prior[{offset}:]",
                "delete(m)",
                f"delete({drop})",
                f"n := {access(reader, 'x')}",
                f"delete({other})",
                "return n",
            ]
        )
        paths = []
        for flag in (True, False):
            h = pair()
            table = {key: h.slots["a"]}
            saved = table[key]
            if flag:
                if edit == "clear":
                    table.clear()
                if edit == "remove":
                    del table[key]
                table[key + int(edit == "other")] = h.slots["b"]
            h.slots["x"] = saved if source == "before" else table[key]
            table.clear()
            h.delete(drop)
            h.observe("x", offset)
            h.delete(other)
            paths.append(h.result())
        yield from emitted(
            "maps",
            (key, edit, source, reader, offset, drop),
            lines,
            paths,
            (READERS[reader][0],),
            ("proc",),
        )


def keys():
    """A fresh set owns a separate table, but membership still reads borrowed bytes."""
    for op, edit, timing, literal in product(
        ("copy", "clone", "union", "difference"),
        ("erase", "clear", "other"),
        ("late", "early", "defer"),
        (1, 22, 333, 4444),
    ):
        text = f"item {literal}"
        init = {
            "copy": "s",
            "clone": "sets.clone(s)",
            "union": 's | set[string]{"x"}',
            "difference": 's - set[string]{"x"}',
        }[op]
        lines = ['key := f"item {' + str(literal) + '}"', "s := set[string]{key}", f"t := {init}"]
        if op != "copy":
            lines.append("delete(s)")
        lines.extend(
            [
                "if flag {",
                {"erase": "    t -= key", "clear": "    clear(t)", "other": '    t -= "other"'}[
                    edit
                ],
                "}",
            ]
        )
        if timing == "early":
            lines.append("delete(key)")
        if timing == "defer":
            lines.append("{ defer delete(key) }")
        lines.extend([f'n := "{text}" in t', "delete(t)"])
        if timing == "late":
            lines.append("delete(key)")
        lines.extend(["if n { return 1 }", "return 0"])
        paths = []
        for flag in (True, False):
            h = Heap()
            h.allocate("key", text.encode())
            source = {text: h.slots["key"]}
            target = source if op == "copy" else dict(source)
            if op != "copy":
                source.clear()
            if flag:
                if edit == "erase":
                    target.pop(text)
                elif edit == "clear":
                    target.clear()
                else:
                    target.pop("other", None)
            if timing != "late":
                h.delete("key")
            if text in target:
                h.slots["borrow"] = target[text]
                h.observe("borrow")
            h.value = int(text in target)
            if timing == "late":
                h.delete("key")
            paths.append(h.result())
        yield from emitted(
            "keys",
            (op, edit, timing, literal),
            lines,
            paths,
            ('import sets "thor:sets"' if op == "clone" else "",),
            ("proc",),
        )


def arenas():
    """A region bulk release does not affect a different arena or later generation."""
    for shape, reader, offset, reset, select in product(
        SHAPES, READERS, (0, 1), ("reset", "destroy", "defer"), ("old", "other", "replace", "saved")
    ):
        create, x = SHAPES[shape]
        lines = []
        for arena, local, value in (("one", "a", 11), ("two", "b", 21)):
            lines.extend(
                [
                    arena + ": pool.Arena",
                    f'pool.arena_init_growing(&{arena}) or_else panic("arena")',
                    f"{local} := make([]int, 2, pool.arena_allocator(&{arena}))",
                    f"{local}[0] = {value}",
                    f"{local}[1] = {value + 1}",
                ]
            )
        lines.append(create.format(f"a[{offset}:]"))
        if select == "saved":
            lines.append(f"prior := {x}")
        lines.append("if flag {")
        if reset == "destroy":
            lines.append("    pool.arena_destroy(&one)")
        elif reset == "defer":
            lines.append("    { defer pool.arena_free_all(&one) }")
        else:
            lines.append("    pool.arena_free_all(&one)")
        if select == "other":
            lines.append(f"    {x} = b[{offset}:]")
        if select in ("replace", "saved"):
            if reset == "destroy":
                lines.append('    pool.arena_init_growing(&one) or_else panic("reinit")')
            lines.extend(
                [
                    "    fresh := make([]int, 2, pool.arena_allocator(&one))",
                    "    fresh[0] = 31",
                    "    fresh[1] = 32",
                    f"    {x} = fresh[{offset}:]",
                ]
            )
        lines.append("}")
        lines.append("n := " + access(reader, "prior" if select == "saved" else x))
        if reset == "destroy" and select not in ("replace", "saved"):
            lines.append("if !flag { pool.arena_destroy(&one) }")
        else:
            lines.append("pool.arena_destroy(&one)")
        lines.extend(["pool.arena_destroy(&two)", "return n"])
        paths = []
        for flag in (True, False):
            h = Heap()
            h.allocate("a", (11, 12))
            h.allocate("b", (21, 22))
            h.bind("x", "a", offset)
            h.bind("prior", "x")
            if flag:
                h.delete("a")
                if select == "other":
                    h.bind("x", "b", offset)
                if select in ("replace", "saved"):
                    h.allocate("a", (31, 32))
                    h.bind("x", "a", offset)
            h.observe("prior" if select == "saved" else "x")
            if h.slots["a"].allocation in h.live:
                h.delete("a")
            h.delete("b")
            paths.append(h.result())
        yield from emitted(
            "arena",
            (shape, reader, offset, reset, select),
            lines,
            paths,
            (
                'import pool "core:mem/virtual"',
                HOLDER if shape == "field" else "",
                READERS[reader][0],
            ),
            ("proc",),
        )


def budgets():
    """Place a final observation after varying numbers of optional allocation outcomes."""
    for count, reader, shape, drop, conditional in product(
        (1, 3, 4, 5, 6, 9, 65), READERS, SHAPES, "ab", (False, True)
    ):
        create, x = SHAPES[shape]
        lines = [
            *PAIR,
            create.format("a[1:]"),
            f"if flag {{ {x} = b[1:] }}",
            f"for i in 0..<{count} {{",
            "    tmp := make([]int, 1)",
            "    if len(tmp)>0 { delete(tmp) }" if conditional else "    delete(tmp)",
            "}",
            f"delete({drop})",
            f"n := {access(reader, x)}",
            "delete(" + ("b" if drop == "a" else "a") + ")",
            "return n",
        ]
        paths = []
        for flag in (True, False):
            h = pair()
            h.bind("x", "b" if flag else "a", 1)
            for _ in range(count):
                h.allocate("tmp", (0,))
                h.delete("tmp")
            h.delete(drop)
            h.observe("x")
            h.delete("b" if drop == "a" else "a")
            paths.append(h.result())
        yield from emitted(
            "budget",
            (count, reader, shape, drop, conditional),
            lines,
            paths,
            (HOLDER if shape == "field" else "", READERS[reader][0]),
        )


def round_three():
    yield from maps()
    yield from keys()
    yield from arenas()
    yield from budgets()


def histories():
    """Pair revisions with unchanged callable signatures and changed lifetime facts."""
    for family, prefix, variants in (
        (growth, "growth-reserve-3-local-0-index-", ("refresh", "save")),
        (loops, "loops-1-swap-local-index-", ("a-False", "b-False")),
        (compositions, "compose-named-True-forward-local-0-conditional-", ("b", "a")),
        (returns, "exits-row-index-a-False-early-", ("read-first", "delete-first")),
        (specialties, "specialize-int-first-forward-", ("late-left-1-True", "a-left-1-True")),
        (maps, "maps-7-replace-before-index-0-", ("b", "a")),
        (arenas, "arena-local-index-0-reset-", ("replace", "saved")),
    ):
        plan = {p.name: p for p in family()}
        for ending in ("fn", "true", "false"):
            a, b = (plan.get(prefix + x + "-" + ending) for x in variants)
            if a and b and a.fault != b.fault:
                yield (b, a) if a.fault else (a, b)
