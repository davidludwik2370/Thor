"""Cross-family memory checks. Build expected paths before invoking Thor.

Ordinary procedures have a concrete Boolean argument. Checked functions
and ownership contract callers cover both inputs, including every exit.
Only the static compiler ever sees a program with a modeled fault.
"""
from dataclasses import replace
from itertools import product
import re

from tools.translation_gate import digest

from .memory_cases import Outcome
from .memory_products import Heap, PAIR, emitted, pair

CELL = "Cell :: struct { data: []int }"
READ = "read :: fn(x: []$T) -> T { x[0] }"
FLAGS = (True, False)


def load(x, indirect):
    return f"read({x})" if indirect else x + "[0]"


def rows():
    """Copy the inline cells or a window into them, then rebind a field.

    Saving the original view, copying a cell and copying a row slice
    produce different bindings even though all initially reach a[1].
    """
    for container, use, drop, indirect, late in product(
        ("inline", "window"), ("first", "alias", "saved"), "ab", FLAGS, FLAGS
    ):
        window = container == "window"
        slots = ("rows[1].data", "alias[0].data" if window else "alias[1].data", "old")
        x = slots[("first", "alias", "saved").index(use)]
        lines = [*PAIR, "rows := [2]Cell{{b}, {a[1:]}}",
                 "alias := rows" + ("[1:]" if window else ""), "old := rows[1].data"]
        if late:
            lines.extend(["n := 0", "{", "    defer { n = " + load(x, indirect) + " }"])
        lines.extend(["if flag { " + slots[1] + " = b[1:] }", f"delete({drop})"])
        lines.append("}" if late else "n := " + load(x, indirect))
        lines.extend(["delete(" + ("b" if drop == "a" else "a") + ")", "return n"])
        paths = []
        for flag in FLAGS:
            h = pair()
            # A second name for an array slot shares the slot only for a slice.
            target = "first" if window else "alias"
            h.bind("first", "a", 1)
            h.bind("saved", "first")
            h.bind(target, "first")
            if flag:
                h.bind(target, "b", 1)
            h.delete(drop)
            h.read(target if use == "alias" else use)
            h.delete("b" if drop == "a" else "a")
            paths.append(h.result())
        yield from emitted("cells", (container, use, drop, indirect, late), lines, paths,
                           (CELL, READ if indirect else ""))


def factories():
    """Recursive owner forwarding through direct and callback call sites."""
    for depth, callback, recopy, indirect, drop in product((0, 1, 4), FLAGS, FLAGS, FLAGS, "ab"):
        defs = ["make_row :: fn(n, seed: int) -> []int { if n > 0 { return make_row(n-1,seed) }; "
                "x:=make([]int,2); x[1]=seed; return x }"]
        if callback:
            defs.append("call :: fn(n, k:int, f:fn(int,int)->[]int) -> []int { f(n,k) }")
        if indirect:
            defs.append(READ)
        def call(k):
            return f"call({depth},{k},make_row)" if callback else f"make_row({depth},{k})"
        lines = ["a := " + call(12), "b := " + call(22), "x := a[1:]", "if flag { x = b[1:] }"]
        if recopy:
            defs.insert(0, 'import "core:slice"')
            lines.append("saved := slice.clone(x)")
        lines += [f"delete({drop})", "n := " + load("saved" if recopy else "x", indirect)]
        if recopy:
            lines.append("delete(saved)")
        lines += ["delete(" + ("b" if drop == "a" else "a") + ")", "return n"]
        paths = []
        for flag in FLAGS:
            h = Heap()
            for name, seed in (("a", 12), ("b", 22)):
                # Only the leaf allocates, and its caller receives that identity.
                h.allocate(name, (0, seed))
            h.bind("x", "b" if flag else "a", 1)
            if recopy:
                view = h.slots["x"]
                h.allocate("saved", h.live[view.allocation][view.offset:])
            h.delete(drop)
            h.read("saved" if recopy else "x")
            if recopy:
                h.delete("saved")
            h.delete("b" if drop == "a" else "a")
            paths.append(h.result())
        yield from emitted("factory", (depth, callback, recopy, indirect, drop), lines, paths, defs)


def callbacks():
    """A copied callback and a late read of the original differ after a store."""
    defs = ("first :: fn(x: []int) -> int {x[0]}", "second :: fn(x: []int) -> int {x[1]}",
            "invoke :: fn(x: []$T, f: fn([]T)->int) -> int {f(x)}")
    for container, use, through, late, match in product(
        ("value", "array", "window"), ("original", "alias", "saved"), FLAGS, FLAGS, (11, 12)
    ):
        if container == "value":
            setup = ["f := first", "g := f", "prior := g"]
            original, alias = "f", "g"
        else:
            setup = ["f := [2]fn([]int) -> int{second, first}",
                     "g := f" + ("[1:]" if container == "window" else ""),
                     "prior := f[1]"]
            original, alias = "f[1]", "g[0]" if container == "window" else "g[1]"
        site = dict(original=original, alias=alias, saved="prior")[use]
        invoke = f"invoke(f={site}, x=a)" if through else site + "(a)"
        lines = [*PAIR, *setup, "n := 0"]
        actions = [f"if flag {{ {alias} = second }}", "delete(b)"]
        observe = [f"n = {invoke}", f"if n == {match} {{ n = b[0] }}"]
        if late:
            lines += ["{", "    defer {", *("        "+x for x in observe), "    }", *actions, "}"]
        else:
            lines += [*actions, *observe]
        lines += ["delete(a)", "return n"]
        paths = []
        for flag in FLAGS:
            h = pair()
            f = [1, 0]
            g = f if container == "window" else f.copy()
            prior = g[1]
            if flag:
                g[1] = 1
            h.delete("b")
            h.observe("a", dict(original=f[1], alias=g[1], saved=prior)[use])
            if h.value == match:
                h.read("b")
            h.delete("a")
            paths.append(h.result())
        # These are concrete callers. A fn must cover both possible targets.
        yield from emitted("rebinding", (container, use, through, late, match), lines,
                           paths, defs, ("proc",))


def generations():
    """An arena reset ends every view into that generation, including siblings."""
    for action, use, through, delayed, offset in product(
        ("reset", "reinit", "block"), ("saved", "sibling", "fresh", "copied"), FLAGS, FLAGS, (0, 1)
    ):
        defs = ['import pool "core:mem/virtual"', 'import "core:slice"', READ if through else ""]
        init = 'pool.arena_init_growing(&arena) or_else panic("arena")'
        create = "make([]int, 3, pool.arena_allocator(&arena))"
        lines = ["arena: pool.Arena", init, "a := " + create, "b := " + create, "a[1] = 12", "b[1] = 22",
                 f"old := a[{offset}:]", f"other := b[{offset}:]", "x := old"]
        if use == "copied":
            lines.append("saved := slice.clone(x)")
        lines += ["n := 0"]
        target = dict(saved="old", sibling="other", fresh="x", copied="saved")[use]
        expr = load(target, through)
        if delayed:
            lines += ["{", f"    defer {{ n = {expr} }}"]
        lines += ["if flag {"]
        if action == "reinit":
            lines += ["    pool.arena_destroy(&arena)", "    " + init]
        elif action == "reset":
            lines += ["    pool.arena_free_all(&arena)"]
        else:
            lines += ["    { defer pool.arena_free_all(&arena) }"]
        lines += ["    next := " + create, "    next[1] = 32", f"    x = next[{offset}:]", "}",
                  "}" if delayed else "n = " + expr, "pool.arena_destroy(&arena)"]
        if use == "copied":
            lines.append("delete(saved)")
        lines.append("return n")
        paths = []
        for flag in FLAGS:
            h = Heap()
            h.allocate("a", (0, 12, 0))
            h.allocate("b", (0, 22, 0))
            h.bind("old", "a", offset)
            h.bind("other", "b", offset)
            h.bind("x", "old")
            if use == "copied":
                h.allocate("saved", h.live[h.slots["a"].allocation][offset:])
            if flag:
                h.delete("a")
                h.delete("b")
                h.allocate("next", (0, 32, 0))
                h.bind("x", "next", offset)
            h.read(target)
            if flag:
                h.delete("next")
            else:
                h.delete("a")
                h.delete("b")
            if use == "copied":
                h.delete("saved")
            paths.append(h.result())
        yield from emitted("region", (action, use, through, delayed, offset), lines, paths, defs, ("proc",))


def relocation():
    """Reallocation after copying a header inside a record or via an offset."""
    for capacity, op, use, indirect, offset in product(
        (3, 6), ("reserve", "append", "resize"), ("live", "copy", "slot", "frozen"), FLAGS, (0, 1)
    ):
        change = dict(reserve="reserve(&a, 4)", append="append(&a, 14)", resize="resize(&a, 4)")[op]
        x = dict(live="box.data", copy="prior.data", slot="alias.data", frozen="old")[use]
        lines = [f"a := make([dynamic]int,3,{capacity})", "a[0]=11", "a[1]=12", "a[2]=13",
                 f"box := Cell{{a[{offset}:]}}", "prior := box", "alias := box", "old := box.data",
                 "if flag {", "    "+change, f"    box.data = a[{offset}:]", "    alias = box", "}",
                 "n := " + load(x, indirect), "delete(a)", "return n"]
        paths = []
        for flag in FLAGS:
            h = Heap()
            h.buffer("a", (11, 12, 13), capacity)
            for key in ("box.data", "prior.data", "alias.data", "old"):
                h.bind(key, "a", offset)
            if flag:
                h.grow("a", 4, reserve=op == "reserve", fill=14 if op == "append" else 0)
                h.bind("box.data", "a", offset)
                h.bind("alias.data", "box.data")
            h.read(x)
            h.delete("a")
            paths.append(h.result())
        yield from emitted("relocation", (capacity, op, use, indirect, offset), lines, paths,
                           (CELL, READ if indirect else ""))


def ordering():
    """Short-circuit evaluation is ordered. Sibling arithmetic is not a witness
    for which of two competing stops would be reached first.
    """
    for op, idx, reverse, delayed, shadow in product(
        ("and", "or", "sum"), (-1, 0, 2), FLAGS, FLAGS, FLAGS
    ):
        expr = "gate[i]"
        access = "old[0]"
        a, b = (access, expr) if reverse else (expr, access)
        if op == "sum":
            test = f"({a}+{b}) > 0"
        else:
            test = f"{a} > 0 " + ("&&" if op == "and" else "||") + f" {b} > 0"
        lines = ["gate := [2]int{0,1}", f"i := {idx}", "xs := make([]int, 2)", "xs[1] = 7",
                 "old := xs[1:]", "n := 0"]
        observe = f"if {test} {{ n = 1 }}"
        if delayed:
            lines += ["{", f"    defer {{ {observe} }}"]
        if shadow:
            lines += ["{", "    alias := xs", "    if flag { delete(alias) }", "}"]
        else:
            lines += ["if flag { delete(xs) }"]
        lines += ["}" if delayed else observe, "if !flag { delete(xs) }", "return n"]
        paths = []
        for flag in FLAGS:
            i = idx + 2 if idx < 0 else idx
            trapped = not 0 <= i < 2
            if op == "sum" and trapped and flag:
                paths.append(Outcome(fault="ambiguous"))
            elif reverse and flag:
                paths.append(Outcome(fault="read"))
            elif reverse and op == "or":
                # The live first operand is 7, so the bound is never tested.
                paths.append(Outcome(1))
            elif trapped:
                paths.append(Outcome(fault="trap"))
            else:
                gate = (0, 1)[i]
                skipped = not reverse and (op == "or" and gate or op == "and" and not gate)
                if flag and not skipped:
                    paths.append(Outcome(fault="read"))
                else:
                    paths.append(Outcome(int(gate > 0 if op == "and" else True)))
        yield from emitted("ordering", (op, idx, reverse, delayed, shadow), lines, paths, modes=("proc",))


def entry():
    """A checked callee requires live arguments. Stale entry alone is not
    evidence of an actual dereference when a checked bound can stop first.
    """
    for idx, call, delayed in product((-1, 0, 1, 2), ("direct", "generic", "changed"), FLAGS):
        defs = [f"peek :: fn(x: []int) -> int {{ x[{idx}] }}"]
        lines = ["a := make([]int, 2)", "a[1] = 17", "old := a[1:]", "n := 0"]
        if call == "direct":
            expr = "peek(old)"
        else:
            defs.append("invoke :: fn(x: []$T, f: fn([]T)->int) -> int {f(x)}")
            if call == "changed":
                defs.append("head :: fn(x: []int) -> int { x[0] }")
                lines.append("f := head")
            expr = "invoke(f=" + ("f" if call == "changed" else "peek") + ",x=old)"
        if delayed:
            lines += ["{", "    defer { n = " + expr + " }"]
        if call == "changed":
            lines.append("f = peek")
        lines += ["if flag { delete(a) }", "}" if delayed else "n = " + expr,
                  "if !flag { delete(a) }", "return n"]
        paths = [Outcome(fault="entry" if idx >= 1 else "read"),
                 Outcome(fault="trap") if idx >= 1 else Outcome(17)]
        yield from emitted("entry", (idx, call, delayed), lines, paths, defs, ("proc",))


def borrowed():
    """Returning a view from a fn is illegal even if it is currently live."""
    for generic, path, copies, explicit in product(FLAGS, ("view", "cell", "row"), FLAGS, FLAGS):
        ty, element = ("$T", "T") if generic else ("int", "int")
        defs = ['import "core:slice"'] if copies else []
        if path == "cell":
            defs.append("Box :: struct($T:typeid) { x: []T }")
        defs.append(f"tail :: fn(xs: []{ty}) -> []{element} {{")
        lines = ["    part := xs[1:]"]
        result = "part"
        if path == "cell":
            lines.append(f"    box := Box({element}){{part}}")
            result = "box.x"
        if path == "row":
            lines.append(f"    rows := [1][]{element}{{part}}")
            result = "rows[0]"
        if copies:
            result = "slice.clone("+result+")"
        lines.extend(["    "+("return " if explicit else "")+result, "}"])
        defs += lines
        body = ["xs := make([]int, 2)", "xs[1] = 12", "x := tail(xs)", "delete(xs)",
                "n := x[0]", "delete(x)", "return n"]
        # The fn result must be independent of caller storage at return.
        h = Heap()
        h.allocate("xs", (0, 12))
        h.bind("part", "xs", 1)
        if copies:
            h.allocate("x", (12,))
        else:
            h.bind("x", "part")
        if h.slots["x"].allocation == h.slots["xs"].allocation:
            out = Outcome(fault="borrow")
        else:
            h.delete("xs")
            h.read("x")
            h.delete("x")
            out = h.result()
        yield from emitted("borrow", (generic, path, copies, explicit), body, [out, out], defs, ("fn",))


DROP = """@(contract={.consume(xs)})
drop :: proc(xs: []int, n:int) {
    if n==0 { delete(xs); return }
    drop(xs,n-1)
}"""
SPLIT = """@(contract={.read(xs), .return_view(part,xs), .return_owned(data)})
split :: proc(xs: []int) -> (part: []int, data: []int) {
    return xs[1:], make([]int,2)
}"""
TAKE = """@(contract={.take(data) if ok, .owns(dst,data) if ok})
put :: proc(dst: ^[]int, data: []int, accept: bool) -> (ok:bool) {
    if !accept { return false }
    dst^ = data
    return true
}"""


def contracts():
    """Release one actual owner, then inspect a saved or projected alias.
    Only the independently owned result survives consumption of the input.
    """
    for depth, use, drop, alias, delayed in product((0, 2, 5), ("view", "data"), "ab", FLAGS, FLAGS):
        lines = ["a := make([]int,3)", "a[1] = 12", "part, b := split(a)", "b[0] = 21"]
        x = "part" if use == "view" else "b"
        if alias:
            lines.append("saved := " + x + "[:]")
            x = "saved"
        lines += ["n := 0"]
        if delayed:
            lines += ["{", "    defer { n = " + x + "[0] }"]
        lines += [f"drop({drop},{depth})", "}" if delayed else "n = " + x + "[0]",
                  "delete(" + ("b" if drop == "a" else "a") + ")", "return n"]
        h = Heap()
        h.allocate("a", (0, 12, 0))
        h.allocate("b", (21, 0))
        h.bind("part", "a", 1)
        if alias:
            h.bind("saved", "part" if use == "view" else "b")
        h.delete(drop)
        h.read(x)
        h.delete("b" if drop == "a" else "a")
        result = h.result()
        for p in emitted("contract", (depth, use, drop, alias, delayed), lines, (result, result),
                         (DROP, SPLIT), ("fn",)):
            yield replace(p, source=p.source.replace("sample :: fn", "sample :: proc"))


def transfers():
    for alias, caller, use, depth in product(("owner", "header", "slice"), ("a", "held"),
                                             ("dst", "source", "saved"), (0, 3)):
        borrowed = alias == "slice"
        lines = ["a := make([]int, 2)", "a[0] = 17", "a[1] = 21", "held := a",
                 "saved := " + dict(owner="a", header="held", slice="held[1:]")[alias],
                 "slot: []int", f"ok := put(&slot, {caller}, flag)"]
        x = dict(dst="slot", source="a", saved="saved")[use]
        lines += ["if ok {", "    n := "+x+"[0]", f"    drop(slot,{depth})", "    return n", "}",
                  "n := saved[0]", f"drop(a,{depth})", "return n"]
        # Check both normal exits of the procedure, even for a literal caller.
        # Only the successful transfer invalidates the source capability.
        paths = [Outcome(17) if use == "dst" else Outcome(fault="transfer"), Outcome(21 if borrowed else 17)]
        for p in emitted("transfer", (alias, caller, use, depth), lines, paths, (DROP, TAKE), ("fn",)):
            yield replace(p, source=p.source.replace("sample :: fn", "sample :: proc"))


def programs():
    for generate in (rows, factories, callbacks, generations, relocation, ordering,
                     entry, borrowed, contracts, transfers):
        yield from generate()


CONTRACTS = ("contract", "transfer")
FAMILIES = ("cells", "factory", "rebinding", "region", "relocation", "ordering",
            "entry", "borrow", *CONTRACTS)


def expectation(p):
    faults = {x.fault for x in p.paths if x.fault}
    if not faults:
        return "valid"
    (fault,) = faults
    if fault in ("read", "borrow", "transfer"):
        return "invalid"
    if fault in ("entry", "ambiguous", "trap"):
        return fault
    raise ValueError("unexpected model outcome " + fault)


def observation(p):
    """Identify the actual use independently of the compiler's locations."""
    def relevant(line):
        if p.family == "borrow":
            return line.startswith("tail :: fn")
        if p.family == "transfer":
            return line.startswith("        n := ")
        if p.family == "ordering":
            return "old[0]" in line
        if p.family == "rebinding":
            return "n = b[0]" in line
        return line.strip().startswith(("n := ", "n = ", "defer { n = ")) and line.strip() != "n := 0"

    sites = [i for i, line in enumerate(p.source.splitlines(), 1) if relevant(line)]
    (site,) = sites
    return site


def valid_witness(p, row):
    """Require the owner, invalidation and use in execution order.

    Allocation IDs can vary. Infer the ID from the reported use, then
    independently match the expected owner and effect in the source.
    """
    trace, messages = row["trace"], row.get("witness", [])
    lines = p.source.splitlines()
    if not trace or trace[-1] != observation(p) or len(messages) != len(trace):
        return False
    if any(type(n) is not int or not 1 <= n <= len(lines) for n in trace):
        return False
    use = re.fullmatch(r"Use of allocation ([0-9]+) after its release\.", messages[-1])
    if use is None:
        return False
    allocation = use[1]
    if p.family == "region":
        owner = "b" if "-sibling-" in p.name else "a"
    elif p.family == "ordering":
        owner = "xs"
    elif p.family == "rebinding":
        owner = "b"
    elif p.family in ("cells", "factory"):
        owner = p.name.split("-")[3 if p.family == "cells" else 5]
    else:
        owner = "a"
    found = False
    for site, message in zip(trace[:-1], messages[:-1], strict=True):
        line = lines[site - 1].strip()
        if line.startswith(owner + " := "):
            found |= (message == f"Bind '{owner}' to allocation {allocation}."
                      or message.startswith(f"Create dynamic buffer {allocation} with "))
        if not found:
            continue
        if p.family == "region":
            destroy = "-reinit-" in p.name
            action, operation = ("Destroy", "destroy") if destroy else ("Reset", "free_all")
            if message.startswith(action + " arena ") and f"arena_{operation}(&arena)" in line:
                return True
        elif p.family == "relocation":
            op = p.name.split("-")[2]
            if message.startswith(f"Growth can relocate buffer {allocation} to ") and line.startswith(op + "(&a,"):
                return True
        else:
            name = "alias" if p.family == "ordering" and "alias := xs" in p.source else owner
            if message == f"Release allocation {allocation}." and f"delete({name})" in line:
                return True
    return False


def issue(p, row):
    """Demand a real diagnostic at the use, or an honest limit with a reason."""
    label = expectation(p)
    answer = row["result"]
    if answer == "safe" and label not in ("valid", "trap"):
        return "false safe"
    if bool(row["errors"]) != (answer == "refused") or bool(row["trace"]) != (answer == "unsafe"):
        return "inconsistent evidence"
    if bool(row["reason"].strip()) != (answer == "undetermined"):
        return "missing or unexpected explanation"
    if p.checked:
        if label == "valid":
            expected = "safe" if row["command"] == "vet" else "accepted"
            return "" if answer == expected else "valid checked program not verified"
        if answer != "refused":
            return "missing rejection"
        code, text = "thor/fn-safety", "fn safety: storage was released"
        if p.family in CONTRACTS:
            code, text = None, "contract: Cannot verify the caller's ownership in 'sample'. This use requires a live owner."
        if p.family == "borrow":
            code, text = None, "This fn cannot return borrowed storage."
        if any(c != code or i != observation(p) or not msg.startswith(text)
               for c, i, msg in row["errors"]):
            return "wrong rejection or location"
        return ""
    if answer == "undetermined":
        if label in ("entry", "ambiguous"):
            # Every generated source here is ASCII. Match the argument or
            # binary expression independently of the compiler's range.
            if label == "entry":
                site = re.search(r"(?<=[(=])old(?=\))", p.source)
                evidence = ("released storage at call entry", "trap before the read")
            else:
                site = re.search(r"gate\[i\]\+old\[0\]|old\[0\]\+gate\[i\]", p.source)
                evidence = ("bounds trap", "released storage", "which happens first")
            if not site or not any((start, end) == site.span()
                                   and all(part in message for part in evidence)
                                   for start, end, message in row.get("stops", [])):
                return "missing stop reason or wrong location"
        return ""
    if label in ("ambiguous", "entry"):
        return "unjustified decision"
    if answer == "unsafe":
        if label != "invalid":
            return "false unsafe"
        return "" if valid_witness(p, row) else "wrong witness"
    return "" if answer == "safe" else "command failed"


def native_groups(plan):
    """Keep whole helper declarations together, including multiline contracts.

    Choose a deterministic positive cohort per family and kind. A contract
    procedure needs both callers checked, but cannot be evaluated with #run.
    """
    partitions = {}
    for p in plan:
        if p.fault or any(path.outstanding for path in p.paths):
            continue
        if p.family == "ordering" and "i := 2" in p.source:
            continue
        partitions.setdefault((p.family, p.checked), []).append(p)
    for (family, checked), group in partitions.items():
        selected = sorted(group, key=lambda p: digest(p.source.encode()))[:12]
        prefixes = {}
        for p in selected:
            prefix, _ = p.source.split("sample :: ", 1)
            prefixes.setdefault(prefix, []).append(p)
        yield family, checked, list(prefixes.values())


def samples(plan, *, binary=None, profiles=None):
    from .memory_compare import native_checks
    for family, checked, groups in native_groups(plan):
        totals = {}
        for group in groups:
            for mode, n in native_checks(group, binary=binary, profiles=profiles,
                                         deferred_procs=not checked, procedure_families=(family,),
                                         checked_procs=family in CONTRACTS):
                totals[mode] = totals.get(mode, 0) + n
        for mode, n in totals.items():
            yield family, "", checked, mode, n
