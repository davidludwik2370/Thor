"""Compare composed, bounded source families against independent concrete outcomes."""

import argparse
from collections import Counter
from dataclasses import asdict
import json
from pathlib import Path
import tempfile
import time

from tests.native_paths import rust_binary
from tools.translation_gate import digest, fingerprint, require
from . import memory_compare as compare
from . import memory_products as products
from . import memory_mixed as mixed
from . import memory_interactions as interactions


# Minimum correct decisions on the fixed inputs. These counts only measure
# precision. The independent model checks every decision, including new ones.
MIN_DECISIONS = {
    "one": {"growth": (1248, 288), "nested": (960, 960), "loops": (768, 768)},
    "two": {"compose": (768, 768), "exits": (1152, 384), "specialize": (768, 384)},
    "three": {
        "maps": (384, 384),
        "keys": (160, 128),
        "arena": (432, 144),
        "budget": (336, 336),
    },
    "four": {"mixed": (3830, 2838)},
    "five": {
        "cells": (48, 48), "factory": (72, 24), "rebinding": (48, 48),
        "region": (144, 48), "relocation": (168, 24),
        "ordering": (60, 48), "entry": (12, 12),
    },
}


def precision_losses(counts, round_name):
    losses = {}
    for family, floor in MIN_DECISIONS[round_name].items():
        for expected, decision, minimum in zip(
            ("valid", "invalid"), ("safe", "unsafe"), floor, strict=True
        ):
            actual = counts[family, "proc", "vet", expected, decision]
            if actual < minimum:
                losses[family, decision] = minimum - actual
    if round_name == "five":
        for family, minimum in (("ordering", 20), ("entry", 12)):
            actual = counts[family, "proc", "vet", "trap", "safe"]
            if actual < minimum:
                losses[family, "trap"] = minimum - actual
    return losses


def subject(p):
    if p.family in interactions.CONTRACTS:
        return "contract-proc"
    return "fn" if p.checked else "proc"


def issue(p, row):
    """An open proof is neither a pass for precision nor a counterexample."""
    if p.family in interactions.FAMILIES:
        return interactions.issue(p, row)
    result = row["result"]
    if p.fault and result == "safe":
        return "false safe"
    if p.checked:
        if result == "refused":
            if not row["errors"] or any(
                code
                not in {
                    "thor/fn-safety",
                    "thor/fn-safety-unverified",
                    "thor/fn-owner-cleanup",
                }
                for code, _, _ in row["errors"]
            ):
                return "unrelated refusal"
            if not p.fault:
                return "valid fn refused"
            if not any(
                code == "thor/fn-safety" and line in observation_sites(p)
                for code, line, _ in row["errors"]
            ):
                return "missing first fault diagnostic"
            return ""
        if p.fault:
            return "missing fn rejection"
        if result == "accepted" and row["command"] == "transpile":
            return ""
        if row["command"] != "vet":
            return "bad transpile result"
        if result == "undetermined":
            return "missing proof for valid fn"
    if result == "undetermined":
        return "" if row["reason"] else "missing explanation"
    if result == "unsafe":
        if not p.fault:
            return "false unsafe"
        if not row["trace"] or row["trace"][-1] not in observation_sites(p):
            return "wrong witness"
        return ""
    return "" if result == "safe" else "command failed"


def observation_sites(p):
    lines = p.source.splitlines()
    if p.family == "mixed" and any("defer { n = " in line for line in lines):
        return {i for i, line in enumerate(lines, 1) if "defer { n = " in line}
    if p.family == "exits":
        sites = [
            n
            for n, line in enumerate(lines, 1)
            if line.strip().startswith("defer { n = ")
        ]
        if len(sites) == 2 and not p.checked:
            sites = [sites[0 if p.name.endswith("-true") else 1]]
        return set(sites)
    return {n for n, line in enumerate(lines, 1) if line.strip().startswith("n := ")}


def batches(plan, jobs, binary):
    """Check the real commands, including both independently on checked bodies."""
    for vet, group in ((False, plan), (True, [p for p in plan if p.checked])):
        for start in range(0, len(group), 512):
            chunk = group[start : start + 512]
            yield from zip(
                chunk, compare.run(chunk, jobs, binary, through_vet=vet), strict=True
            )


def reduce_row(p, row, scenario, binary=None):
    """Keep the same input, fault class and disagreement, even on a smaller source."""
    command = row["command"]
    discrepancy = row["mismatch"]

    def matches(candidate):
        example = next(entry for entry in candidate.entries() if entry.name == p.name)
        if tuple(x.fault for x in example.paths) != tuple(x.fault for x in p.paths):
            return False
        observed = next(compare.run([example], 1, binary, through_vet=command == "vet"))
        return (
            observed["result"] == row["result"]
            and issue(example, observed) == discrepancy
        )

    reduced = mixed.reduce_actions(scenario, matches)
    example = next(entry for entry in reduced.entries() if entry.name == p.name)
    return {
        "source": example.source,
        "scenario": asdict(reduced),
        "paths": [asdict(x) for x in example.paths],
    }


def run(plan, output, jobs=3, binary=None, *, scenarios=()):
    binary = binary or rust_binary()
    identity = digest(binary.read_bytes())
    require(
        plan
        and len(plan) == len({p.name for p in plan}) == len({p.source for p in plan}),
        "empty or repeated source",
    )
    require(
        all(not path.outstanding for p in plan for path in p.paths),
        "unaccounted allocation in plan",
    )
    print(
        "programs",
        len(plan),
        fingerprint([compare.signature(p) for p in plan]),
        "compiler",
        identity,
        flush=True,
    )
    failures = Counter()
    counts = Counter()
    transpiled = {}
    reductions = {s.number: s for s in scenarios}
    start = time.monotonic()
    with output.open("x", encoding="utf8") as out:
        for i, (p, row) in enumerate(batches(plan, jobs, binary), 1):
            problem = issue(p, row)
            if p.checked:
                admitted = row["result"] != "refused"
                if row["command"] == "transpile":
                    transpiled[p.name] = admitted
                elif transpiled[p.name] != admitted and not problem:
                    problem = "admission differs across commands"
            row["mismatch"] = problem
            if problem:
                failures[problem] += 1
                if failures[problem] <= 3:
                    print(p.name, problem, flush=True)
                    if (
                        p.family == "mixed"
                        and reductions
                        and problem != "admission differs across commands"
                    ):
                        scenario = reductions[int(p.name.split("-")[2])]
                        try:
                            row["reduced"] = reduce_row(p, row, scenario, binary)
                        except ValueError as exc:
                            # A transient disagreement still fails the run.
                            row["reduction_error"] = str(exc)
            counts[
                p.family,
                subject(p),
                row["command"],
                row["expected"],
                row["result"],
            ] += 1
            print(json.dumps(row), file=out, flush=True)
            if i % 500 == 0:
                print(i, round(time.monotonic() - start, 2), flush=True)
    require(digest(binary.read_bytes()) == identity, "binary changed")
    for k, n in sorted(counts.items()):
        print(*k, n)
    print(
        "checks",
        sum(counts.values()),
        "seconds",
        round(time.monotonic() - start, 2),
        "disagreements",
        dict(failures),
    )
    return counts, failures


def native_sample(plan, width=12, *, profiles=None, binary=None):
    """Never execute a negative case or assume an unchecked alternative is live."""
    partitions = {}
    for p in plan:
        if p.fault or any(path.outstanding for path in p.paths):
            continue
        # Factory signatures and specialized helper declarations differ.
        variant = p.name.split("-")[1] if p.family in ("compose", "specialize") else ""
        partitions.setdefault((p.family, variant, p.checked), []).append(p)
    for (family, variant, checked), group in partitions.items():
        chosen = sorted(group, key=lambda p: digest(p.source.encode()))[:width]
        for mode, n in compare.native_checks(
            chosen,
            binary=binary,
            profiles=profiles,
            deferred_procs=not checked,
            procedure_families=(family,),
        ):
            yield family, variant, checked, mode, n


def replay_cache(binary=None):
    """Compare same-path edits with empty caches, including failed intermediate checks."""
    binary = binary or rust_binary()
    with tempfile.TemporaryDirectory(prefix="thor-differential-cache-") as tmp:
        root = Path(tmp).resolve()
        for i, (good, bad) in enumerate(products.histories()):
            project = root / str(i)
            project.mkdir()
            # Keep the source path fixed even for the two cold reference checks.
            for vet in (False, True) if good.checked else (False,):
                expected = {}
                for p in (good, bad):
                    with tempfile.TemporaryDirectory(dir=root) as fresh:
                        row = compare.inspect_revision(
                            p, project, Path(fresh), binary, through_vet=vet
                        )
                    require(not issue(p, row), f"{p.name}: cold reference disagrees")
                    expected[p.name] = row
                for p in (good, good, bad, bad, good):
                    row = compare.inspect_revision(
                        p, project, root / "shared", binary, through_vet=vet
                    )
                    require(
                        not issue(p, row) and row == expected[p.name],
                        f"{p.name}: changed under cache reuse",
                    )
                    yield p.name, row["command"], row["result"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=3)
    parser.add_argument(
        "--round", choices=["one", "two", "three", "four", "five"], required=True
    )
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--seed", type=int, default=mixed.DEFAULT_SEED)
    parser.add_argument("--count", type=int, default=mixed.DEFAULT_COUNT)
    args = parser.parse_args()
    check(args.round, args.out, args.jobs, args.native, args.count, args.seed)


def check(round_name, output, jobs, native, count=mixed.DEFAULT_COUNT, seed=mixed.DEFAULT_SEED):
    scenarios = []
    if round_name == "five":
        plan = list(interactions.programs())
    elif round_name == "four":
        scenarios = list(mixed.scenarios(count, seed))
        plan = [p for s in scenarios for p in s.entries()]
    else:
        plan = list(getattr(products, "round_" + round_name)())
    counts, failures = run(plan, output, jobs, scenarios=scenarios)
    fixed = round_name != "four" or (count, seed) == (
        mixed.DEFAULT_COUNT,
        mixed.DEFAULT_SEED,
    )
    losses = precision_losses(counts, round_name) if fixed else {}
    if losses:
        print("lost decisions", losses)
    if failures or losses:
        raise SystemExit(1)
    cache = []
    if round_name == "three":
        cache = list(replay_cache())
        print("cache replays", len(cache), flush=True)
    samples = []
    if native:
        generate = interactions.samples if round_name == "five" else native_sample
        for obs in generate(plan):
            samples.append(obs)
            print("native", *obs, flush=True)
    return samples, cache


if __name__ == "__main__":
    main()
