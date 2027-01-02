"""Compare finite concrete ownership outcomes against the real static commands."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import json
from pathlib import Path
import subprocess
import tempfile
import time

from tests.native_paths import rust_binary
from tools.translation_gate import digest, fingerprint, require
from . import memory_cases as model, memory_interactions as interactions


def inspect_case(p, root, binary, flags=(), through_vet=False):
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        directory = Path(tmp)
        return inspect_revision(p, directory, root / "cache", binary, flags, through_vet)


def inspect_revision(p, directory, cache, binary, flags=(), through_vet=False):
    """Run one check in a caller-owned temporary project, optionally reusing its cache."""
    src = directory / "main.thor"
    src.write_bytes(p.source.encode())
    cmd = "transpile" if p.checked and not through_vet else "vet"
    options = [] if cmd == "transpile" else ["--unverified", "--vet=lifetime,leak"]
    r = subprocess.run(
        [
            binary,
            cmd,
            src,
            "--comptime=required",
            "--output-dir",
            directory / "out",
            "--cache-dir",
            cache,
            "--diagnostic-format=json",
            *options,
            *flags,
        ],
        capture_output=True,
        text=True,
        cwd=directory,
        timeout=60,
    )
    data = json.loads(r.stderr or "{}")
    if cmd == "transpile" and r.returncode == 0:
        outputs = list((directory / "out").rglob("main.odin"))
        require(len(outputs) == 1 and outputs[0].stat().st_size, p.name + ": missing output")
    require(src.read_bytes() == p.source.encode(), p.name + ": changed input")
    return evaluate(p, r.returncode, data, src, through_vet=through_vet)


def fault_line(p):
    # Locate the user expression, separately from the compiler range.
    (kind,) = {x.fault for x in p.paths if x.fault}
    if p.family == "callbacks":
        text = "free(saved)" if kind == "release" else "_ = saved.value"
    elif p.family == "predicate":
        text = "_ = "
    elif p.family == "defer":
        text = "defer { n = "
    else:
        text = "n := "
    (line,) = [i for i, s in enumerate(p.source.splitlines(), 1) if s.strip().startswith(text)]
    return line


def evaluate(p, status, data, src=None, *, through_vet=False):
    errors = [e for e in data.get("errors", []) if e["type"] == "error"]
    info = data.get("memory_safety")
    trace = []
    command = "transpile" if p.checked and not through_vet else "vet"
    if command == "transpile" or (p.checked and status == 1):
        if status == 1 and errors and info is None:
            result = "refused"
        elif status == 0 and not errors:
            result = "accepted"
        else:
            result = "failed"
    elif info:
        result = info["verdict"]
        trace = [(e.get("pos") or {}).get("line") for e in info["trace"]]
        if (
            errors
            or status != {"unsafe": 3, "safe": 0, "undetermined": 0}[result]
            or bool(trace) != (result == "unsafe")
            or bool(info["undetermined"]) != (result == "undetermined")
        ):
            result = "failed"
    else:
        result = "failed"
    sites = errors or (info["trace"][-1:] if info else [])
    extra = {}
    if p.family in interactions.FAMILIES and result == "unsafe":
        sites = info["trace"]
        extra["witness"] = [e.get("message", "") for e in sites]
    if result == "undetermined" and p.family in ("ordering", "entry"):
        # A structural proof and a concrete path can each explain a stop.
        # Preserve the actual ranges, including a more specific second reason.
        extra["stops"] = [
            [pos.get("offset"), pos.get("end_offset"), event["message"]]
            for event in info["undetermined"]
            if (pos := event.get("pos")) and (not src or Path(pos["file"]).resolve() == src)
        ]
    if src and any(not s.get("pos") or Path(s["pos"]["file"]).resolve() != src for s in sites):
        result = "failed"
    return dict(
        **extra,
        command=command,
        name=p.name,
        expected=interactions.expectation(p) if p.family in interactions.FAMILIES else (
            "invalid" if p.fault else "valid"
        ),
        result=result,
        trace=trace,
        errors=[[e.get("code"), (e.get("pos") or {}).get("line"), e["msgs"][0]] for e in errors],
        reason=(info["undetermined"][0]["message"] if info and info["undetermined"] else ""),
    )


def disagreement(p, row):
    decision = row["result"]
    if p.checked:
        if not p.fault:
            if row["command"] == "vet":
                return "" if decision == "safe" else "missing proof for valid fn"
            return "" if decision == "accepted" else "valid fn rejected"
        if decision == "safe":
            return "false safe"
        if decision != "refused" or not row["errors"]:
            return "missing fn rejection"
        for code, line, message in row["errors"]:
            if (
                code != "thor/fn-safety"
                or line != fault_line(p)
                or "storage was released" not in message
            ):
                return "wrong fn diagnostic"
        return ""
    if decision == "undetermined":
        return "" if row["reason"] else "missing explanation"
    if decision == "safe" and p.fault:
        return "false safe"
    if decision == "unsafe" and not p.fault:
        return "false unsafe"
    if decision == "unsafe" and (not row["trace"] or row["trace"][-1] != fault_line(p)):
        return "wrong witness"
    return "" if decision in ("safe", "unsafe") else "command or response failed"


def signature(p):
    return [p.name, digest(p.source.encode()), [asdict(x) for x in p.paths]]


def precision_losses(counts):
    # Every concrete entry of the reviewed product now has a definite
    # answer. Keep separate floors so dropping a family cannot pass.
    for family, safe, unsafe in (
        ("route", 192, 96),
        ("renew", 96, 48),
        ("defer", 192, 96),
        ("predicate", 384, 384),
        ("callbacks", 108, 108),
        ("handoff", 144, 144),
    ):
        for result, label, floor in (("safe", "valid", safe), ("unsafe", "invalid", unsafe)):
            n = counts["proc-vet", family, label, result]
            if n < floor:
                yield f"{family} {result} fell to {n} (previously {floor})"


def run(plan, jobs=2, binary=None, flags=(), *, through_vet=False):
    binary = binary or rust_binary()
    with tempfile.TemporaryDirectory(prefix="thor-memory-compare-") as tmp:
        root = Path(tmp).resolve()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            yield from pool.map(lambda p: inspect_case(p, root, binary, flags, through_vet), plan)


def native_checks(
    programs,
    *,
    binary=None,
    width=32,
    profiles=None,
    deferred_procs=False,
    procedure_families=("defer",),
    checked_procs=False,
):
    """Run positive controls in batches only after independent static checks."""
    binary = binary or rust_binary()
    if profiles is None:
        profiles = {
            "checked": (),
            "no-assert": ("-disable-assert",),
            "unchecked": ("-o:speed", "-disable-assert", "-no-bounds-check", "-no-type-assert"),
        }
        if not deferred_procs and not checked_procs:
            profiles["staged"] = ()
    require(
        all(not p.fault and p.checked != deferred_procs for p in programs),
        "non-positive native batch",
    )
    with tempfile.TemporaryDirectory(prefix="thor-memory-values-") as temp:
        root = Path(temp).resolve()
        src = root / "main.thor"
        for profile, flags in profiles.items():
            for start in range(0, len(programs), width):
                group = programs[start : start + width]
                source = model.positive_batch(
                    group,
                    staged=profile == "staged",
                    deferred_procs=deferred_procs,
                    procedure_families=procedure_families,
                    checked_procs=checked_procs,
                )
                src.write_bytes(source.encode())
                argv = [
                    binary,
                    "run",
                    src,
                    "--output-dir",
                    root / "out",
                    "--cache-dir",
                    root / "cache",
                    "--comptime=required",
                    "--track-allocations=basic",
                    *flags,
                ]
                r = subprocess.run(argv, capture_output=True, text=True, cwd=root, timeout=180)
                require(
                    r.returncode == 0 and not r.stdout and not r.stderr,
                    f"{profile}, offset {start} ({group[0].name}): {r.stderr[:710]}{r.stdout[:90]}",
                )
                yield profile, sum(len(p.paths) for p in group)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--native", action="store_true", help="also execute valid fn and deferred proc inputs"
    )
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = cli.parse_args()
    check(args.out, args.jobs, args.native)


def check(output, jobs, native):
    plan = list(model.cases())
    expected = fingerprint(list(map(signature, plan)))
    require(len(plan) == len({p.name for p in plan}), "duplicate example")
    require(len(plan) == len({p.source for p in plan}), "duplicate source")
    binary = rust_binary()
    identity = digest(binary.read_bytes())
    print("programs", len(plan), expected, "compiler", identity, flush=True)
    failures = 0
    counts = Counter()
    start = time.monotonic()

    def requests():
        for through_vet, group in [(False, plan), (True, [p for p in plan if p.checked])]:
            results = run(group, jobs, binary, through_vet=through_vet)
            yield from zip(group, results, strict=True)

    with output.open("x", encoding="utf8") as out:
        for i, (p, row) in enumerate(requests(), 1):
            result = row["result"]
            row["mismatch"] = disagreement(p, row)
            if row["mismatch"]:
                failures += 1
                print(p.name, row["mismatch"], flush=True)
            counts[
                "fn-" + row["command"] if p.checked else "proc-vet",
                p.family,
                row["expected"],
                result,
            ] += 1
            print(json.dumps(row), file=out, flush=True)
            if i % 150 == 0:
                print(i, round(time.monotonic() - start, 2), flush=True)
    for k, v in sorted(counts.items()):
        print(*k, v)
    losses = list(precision_losses(counts))
    for loss in losses:
        print(loss)
    print(
        "static seconds", round(time.monotonic() - start, 2), "disagreements", failures, flush=True
    )
    if failures or losses:
        raise SystemExit(1)
    totals = Counter()
    if native:
        deferred = [p for p in plan if not p.checked and p.family == "defer" and not p.fault]
        for profile, n in native_checks(deferred, binary=binary, deferred_procs=True):
            totals["defer-" + profile] += n
        positives = [p for p in plan if p.checked and not p.fault]
        for profile, n in native_checks(positives, binary=binary):
            totals[profile] += n
        print("matched paths", dict(totals), "total seconds", round(time.monotonic() - start, 2))
    require(identity == digest(binary.read_bytes()), "compiler changed during comparison")
    return dict(totals)


if __name__ == "__main__":
    main()
