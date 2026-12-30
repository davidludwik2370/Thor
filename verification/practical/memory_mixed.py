"""Seeded, typed operation sequences with an independent interpreter and reducer.

Reduction removes whole operations and re-evaluates the remaining program.
It never edits source substrings or borrows expected answers from the checker.
"""

from dataclasses import dataclass, replace
from random import Random

from .memory_products import HOLDER, PAIR, READERS, SHAPES, access, emitted, pair

DEFAULT_SEED = 73129
DEFAULT_COUNT = 3334
OPS = ("assign", "save", "rotate", "shadow", "deferred", "renew", "loop", "offset", "copy")


@dataclass(frozen=True)
class Operation:
    kind: str
    guard: str
    owner: str
    offset: int


@dataclass(frozen=True)
class Scenario:
    seed: int
    number: int
    actions: tuple
    shape: str
    reader: str
    release: str
    order: str

    def entries(self):
        lines = render(self)
        outcomes = [execute(self, flag) for flag in (True, False)]
        return tuple(
            emitted(
                "mixed",
                (self.seed, self.number),
                lines,
                outcomes,
                (HOLDER if self.shape == "field" else "", READERS[self.reader][0]),
            )
        )


def render(s):
    create, x = SHAPES[s.shape]
    lines = [*PAIR, create.format("a[1:]"), "y := b[1:]"]
    for op in s.actions:
        owner = op.owner
        target = f"{owner}[{op.offset}:]"
        if op.kind == "assign":
            code = [f"{x} = {target}"]
        elif op.kind == "save":
            code = [f"y = {x}"]
        elif op.kind == "copy":
            code = [f"{x} = y"]
        elif op.kind == "offset":
            code = [f"y = {target}"]
        elif op.kind == "rotate":
            code = [f"{x},y = y,{x}"]
        elif op.kind == "shadow":
            code = [f"y := {target}", f"{x} = y"]
        elif op.kind == "deferred":
            code = [f"defer {{ {x} = y }}", f"y = {target}"]
        elif op.kind == "renew":
            code = [
                f"delete({owner})",
                f"{owner} = make([]int, 3)",
                *(f"{owner}[{i}] = {31 + i}" for i in range(3)),
            ]
        elif op.kind == "loop":
            code = [f"for i in 0..<{op.offset + 1} {{ {x},y = y,{x} }}"]
        else:
            raise ValueError(op.kind)
        prefix = {"yes": "if flag ", "no": "if !flag ", "all": ""}[op.guard]
        lines.extend([prefix + "{", *("    " + line for line in code), "}"])
    read = access(s.reader, x)
    drop = f"delete({s.release})"
    if s.order == "now":
        lines.extend([drop, "n := " + read])
    else:
        lines.extend(["n := 0", "{"])
        actions = [f"defer {{ n = {read} }}", "defer " + drop]
        if s.order == "after":
            actions.reverse()
        lines.extend([*actions, "}"])
    lines.extend(["delete(" + ("a" if s.release == "b" else "b") + ")", "return n"])
    return lines


def execute(s, flag):
    h = pair()
    h.bind("x", "a", 1)
    h.bind("y", "b", 1)
    for op in s.actions:
        if op.guard != "all" and (op.guard == "yes") != flag:
            continue
        if op.kind in ("assign", "shadow"):
            h.bind("x", op.owner, op.offset)
        elif op.kind == "offset":
            h.bind("y", op.owner, op.offset)
        elif op.kind == "deferred":
            h.bind("y", op.owner, op.offset)
            h.bind("x", "y")
        elif op.kind == "save":
            h.bind("y", "x")
        elif op.kind == "copy":
            h.bind("x", "y")
        elif op.kind == "renew":
            h.delete(op.owner)
            h.allocate(op.owner, (31, 32, 33))
        elif op.kind in ("loop", "rotate"):
            if op.kind == "rotate" or op.offset % 2 == 0:
                h.slots["x"], h.slots["y"] = h.slots["y"], h.slots["x"]
        else:
            raise ValueError(op.kind)
    if s.order == "after":
        h.observe("x")
    h.delete(s.release)
    if s.order != "after":
        h.observe("x")
    h.delete("a" if s.release == "b" else "b")
    return h.result()


def scenarios(count=DEFAULT_COUNT, seed=DEFAULT_SEED):
    """The seed and serial number identify a program independently of job order."""
    rng = Random(seed)
    for i in range(count):
        actions = tuple(
            Operation(
                rng.choice(OPS),
                rng.choice(("yes", "no", "all")),
                rng.choice("ab"),
                rng.randrange(3),
            )
            for _ in range(rng.randint(4, 9))
        )
        yield Scenario(
            seed,
            i,
            actions,
            rng.choice(tuple(SHAPES)),
            rng.choice(tuple(READERS)),
            rng.choice("ab"),
            rng.choice(("now", "before", "after")),
        )


def cases(count=DEFAULT_COUNT, seed=DEFAULT_SEED):
    for scenario in scenarios(count, seed):
        yield from scenario.entries()


def reduce_actions(scenario, persists):
    """Return a one-deletion minimal sequence with the same observed discrepancy."""
    if not persists(scenario):
        raise ValueError("original mismatch did not reproduce")
    while True:
        for i in range(len(scenario.actions)):
            smaller = replace(scenario, actions=scenario.actions[:i] + scenario.actions[i + 1 :])
            if persists(smaller):
                scenario = smaller
                break
        else:
            return scenario
