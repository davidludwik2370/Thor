"""Stage 6. Check real isolated compiler edits against independent observations."""
import argparse
from collections import Counter
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile

from tests.native_paths import EXE_SUFFIX
from . import checks as ch, isolated, mutation_probes as probes, mutation_set as edits
from .mutations import LABELS

ALL = edits.TRIALS + edits.CONTROLS + edits.RESERVED
AREAS = ("lowering", "omission", "type", "cleanup")
HERE = Path(__file__).parent


def revision(root):
    files = [*(root/"rust/src").rglob("*"), *(root/"rust/data").rglob("*"),
             *(root/"rust/examples").rglob("*"), root/"rust/build.rs", root/"rust/Cargo.toml",
             root/"rust/Cargo.lock", root/"cli/help.json", root/".cargo/config.toml"]
    return ch.fingerprint({p.relative_to(root).as_posix(): ch.digest(p.read_bytes())
                           for p in files if p.is_file()})


def manifest(*, archived=False):
    ch.require(len({e.name for e in ALL}) == len({(e.file, e.old) for e in ALL}) == len(ALL),
               "repeated edit")
    for e in (() if archived else ALL):
        path = ch.ROOT/"rust/src"/e.file
        ch.require(path.name == e.file and e.old != e.new and path.read_text().count(e.old) == 1,
                   "changed Rust anchor for " + e.name)
    for group in (edits.TRIALS, edits.RESERVED):
        ch.require({e.area for e in group} == set(AREAS), "incomplete edit group")
    return ch.fingerprint([[vars(e) for e in group] for group in (edits.TRIALS, edits.CONTROLS, edits.RESERVED)])


def edit_line(edit):
    source = (ch.ROOT/"rust/src"/edit.file).read_text()
    return source.count("\n", 0, source.index(edit.old)) + 1


def rust_error(trace, edit, line):
    """Require a primary rustc error on the edited lines, never a nearby warning."""
    for entry in trace:
        if entry.get("reason") != "compiler-message":
            continue
        msg = entry["message"]
        if msg["level"] != "error":
            continue
        for span in msg["spans"]:
            if (span["is_primary"] and span["file_name"].replace("\\", "/") == "src/" + edit.file
                    and line <= span["line_start"] <= line + edit.new.count("\n")):
                return {"kind": "unbuildable", "code": (msg.get("code") or {}).get("code"),
                        "line": span["line_start"], "message": msg["message"]}
    return {"kind": "inconclusive", "reason": "no compiler error at edited site"}


def build(root, edit=None):
    # Incremental objects live only for this batch, with one active build.
    # Read Cargo's diagnostics separately from any failures of the host tools.
    ch.require(root.resolve() != ch.ROOT.resolve(), "expected temporary workspace")
    env = dict(os.environ, CARGO_TARGET_DIR=str(root/"artifacts"),
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="1")
    cmd = ["cargo", "build", "--manifest-path", "rust/Cargo.toml", "--locked", "--offline",
           "--bin", "thor-rust", "--jobs", "3", "--message-format=json"]
    result = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=600)
    if result.returncode:
        if edit is None:
            raise ValueError("clean Rust build failed: " + result.stderr[-500:])
        return rust_error(map(json.loads, result.stdout.splitlines()), edit, edit_line(edit))
    binary = root/"artifacts/debug"/("thor-rust" + EXE_SUFFIX)
    ch.require(binary.is_file(), "missing variant compiler")
    return binary


def output(*lines):
    return {"output": list(lines)}


def expected(job):
    if job.command == "run":
        return output(*job.case.lines)
    ch.require(job.command == "vet", "unexpected probe")
    if job.case.error:
        error = job.case.error
        return {"error": error.message, "line": error.line, "code": error.code}
    if job.status == "unsafe":
        return probes.use_after_release(job.case.source)
    ch.require(job.status == "safe", "unexpected verdict")
    return {"verdict": "safe"}


def observation(job, result, src):
    if job.command == "run":
        if (result.returncode == 0 and result.stdout.endswith("\n")
                and json.loads(result.stderr) == {"error_count": 0, "errors": []}):
            return output(*result.stdout.splitlines())
    elif not result.stdout and result.stderr:
        data = json.loads(result.stderr)
        info = data.get("memory_safety")
        errors = [e for e in data["errors"] if e["type"] == "error"]
        if data.get("error_count") != len(errors):
            return {"inconclusive": "inconsistent error count"}
        if result.returncode == 1 and len(errors) == 1 and not info:
            error, = errors
            pos = error["pos"]
            if Path(pos["file"]).resolve() == src:
                return {"error": error["msgs"][0], "line": pos["line"], "code": error.get("code")}
        if not errors and info and not info["undetermined"]:
            if result.returncode == 0 and info["verdict"] == "safe" and not info["trace"]:
                return {"verdict": "safe"}
            if result.returncode == 3 and info["verdict"] == "unsafe" and info["trace"]:
                last = info["trace"][-1]
                if Path(last["pos"]["file"]).resolve() == src:
                    return {"verdict": "unsafe", "line": last["pos"]["line"], "message": last["message"]}
    return {"inconclusive": f"exit {result.returncode}", "detail": result.stderr[:240]}


def observe(job, binary):
    """Run with a new cache, then repeat unchanged in the same project."""
    ch.require(job.command in ("run", "vet"), "unsupported observation")
    env = dict(os.environ, THOR_ROOT=str(ch.ROOT))
    env.pop("THOR_PROFILE", None)
    source = job.case.source.encode()
    pair = {}
    with tempfile.TemporaryDirectory(prefix="thor-observe-") as name:
        work = Path(name).resolve()
        src = work/"main.thor"
        src.write_bytes(source)
        cmd = [binary, job.command, src, "--cache-dir", work/"cache", "--output-dir", work/"out",
               "--comptime=" + job.policy, "-json-errors", *job.flags]
        if job.command == "vet":
            cmd.extend(["--vet=lifetime,leak", "--unverified"])
        for history in ch.HISTORIES:
            try:
                result = subprocess.run(cmd, cwd=work, env=env, timeout=120, capture_output=True, text=True)
                pair[history] = observation(job, result, src)
            except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError, IndexError, AttributeError) as exc:
                pair[history] = {"inconclusive": type(exc).__name__}
            ch.require(src.read_bytes() == source, "source changed during observation")
    return pair


def rows(jobs, binary):
    seen = []
    for job in jobs:
        pair = observe(job, binary)
        seen.append([job.label, pair])
        if pair != dict.fromkeys(ch.HISTORIES, expected(job)):
            break
    return seen


def experiment(root, edit, jobs, clean):
    try:
        with isolated.replacing(root, edit.file, edit.old, edit.new):
            binary = build(root, edit)
            if isinstance(binary, dict):
                return binary
            identity = ch.digest(binary.read_bytes())
            ch.require(identity != clean, "unchanged compiler for " + edit.name)
            observed = rows(jobs, binary)
            ch.require(ch.digest(binary.read_bytes()) == identity, "compiler changed during test")
            return dict(kind="built", compiler=identity, rows=observed)
    except (OSError, subprocess.SubprocessError) as exc:
        return dict(kind="inconclusive", reason=type(exc).__name__)


def passing(jobs):
    return [[j.label, dict.fromkeys(ch.HISTORIES, expected(j))] for j in jobs]


def classify(edit, jobs, record):
    """A survivor finishes the entire panel. Only the exact witness earns a detection."""
    if record["kind"] != "built":
        ch.require(record["kind"] in ("unbuildable", "inconclusive") and "rows" not in record,
                   "invalid build record")
        return record["kind"]
    seen = record["rows"]
    ch.require(0 < len(seen) <= len(jobs), "missing observations")
    for i, (label, pair) in enumerate(seen):
        job = jobs[i]
        ch.require(label == job.label and set(pair) == set(ch.HISTORIES), "wrong probe or history")
        if pair != dict.fromkeys(ch.HISTORIES, expected(job)):
            ch.require(i == len(seen) - 1, "extra observations after divergence")
            witness = probes.witness(edit.name, job)
            if witness is not None and pair == dict.fromkeys(ch.HISTORIES, witness):
                return "detected"
            return "inconclusive"
    ch.require(len(seen) == len(jobs), "truncated panel")
    return "equivalent" if edit.name == "comment-only" else "surviving"


def totals(outcomes):
    counts = Counter(record["result"] for record in outcomes.values())
    ch.require(set(counts) <= set(LABELS), "unknown classification")
    return {k: counts[k] for k in LABELS}


def panels():
    start = tuple(probes.initial())
    full = start + tuple(probes.extended())
    for edit in edits.TRIALS + edits.RESERVED:
        matches = [(job, value) for job in full
                   if (value := probes.witness(edit.name, job)) is not None]
        ch.require(len(matches) == 1 and matches[0][1] != expected(matches[0][0]),
                   "missing or ambiguous witness for " + edit.name)
    return start, full


def plan(groups):
    start, full = panels()
    yield "initial", edits.TRIALS, start
    yield "controls", edits.CONTROLS, full
    survivors = tuple(e for e in edits.TRIALS
                      if groups["initial"]["outcomes"][e.name]["result"] == "surviving")
    yield "retest", survivors, full
    yield "reserved", edits.RESERVED, full


def definition(*, archived=False):
    start, full = panels()
    return dict(edits=manifest(archived=archived), initial=ch.identify(start), expanded=ch.identify(full),
                order=[j.label for j in full], histories=list(ch.HISTORIES),
                witnesses=ch.fingerprint([[e.name, [probes.witness(e.name, j) for j in full]]
                                          for e in ALL]))


def measure(path):
    path = path.resolve()
    stamp = revision(ch.ROOT)
    report = dict(host=ch.modes.host(), source=stamp, plan=definition(), groups={})
    # Never overwrite a previous measurement. Retain partial data on interruption.
    path.touch(exist_ok=False)
    ch.save(path, report)
    with isolated.workspace() as root:
        ch.require(revision(root) == stamp, "incomplete compiler copy")
        clean = build(root)
        report["clean"] = ch.digest(clean.read_bytes())
        full = panels()[1]
        report["baseline"] = rows(full, clean)
        ch.save(path, report)
        ch.require(report["baseline"] == passing(full), "clean compiler failed")
        for name, group, jobs in plan(report["groups"]):
            outcomes = {}
            batch = report["groups"][name] = dict(outcomes=outcomes)
            for edit in group:
                record = experiment(root, edit, jobs, report["clean"])
                ch.require(revision(root) == stamp, "source restoration failed")
                record["result"] = classify(edit, jobs, record)
                outcomes[edit.name] = record
                ch.save(path, report)
                print(name, edit.name, record["result"], flush=True)
            batch["totals"] = totals(outcomes)
            ch.save(path, report)
    verify(path)


ARCHIVE = HERE/"mutation-campaign.json"
ARCHIVE_DIGEST = "7655ff086d51a899cc788c767fd5c5a3f0fe362e06f0eb4a3fd22a87c6472f0a"


def verify(path):
    report = ch.load(path)
    archived = path.resolve() == ARCHIVE.resolve()
    if archived:
        ch.require(ch.fingerprint(report) == ARCHIVE_DIGEST, "published report changed")
    else:
        ch.require(report["source"] == revision(ch.ROOT), "different compiler sources")
    ch.require(report["host"] in ch.CONFIG["targets"] and report["plan"] == definition(archived=archived),
               "different measurement plan")
    ch.require(report["baseline"] == passing(panels()[1]), "missing clean controls")
    groups = report["groups"]
    ch.require(set(groups) == {"initial", "controls", "retest", "reserved"}, "missing group")
    ch.require(re.fullmatch("[0-9a-f]{64}", report["clean"]), "missing clean binary identity")
    builds = {}
    for name, group, jobs in plan(groups):
        batch = groups[name]
        outcomes = batch["outcomes"]
        ch.require(set(outcomes) == {edit.name for edit in group} and
                   totals(outcomes) == batch["totals"], "incomplete group " + name)
        for edit in group:
            record = outcomes[edit.name]
            result = classify(edit, jobs, record)
            allowed = ("detected", "surviving") if name == "initial" else ("detected",)
            if edit.name == "bad-rust-type":
                allowed = ("unbuildable",)
                # The pinned record fixes the historical source location. Check
                # live reports against the current lines even after unrelated edits.
                ch.require(record.get("code") == "E0308" and
                           (archived or record.get("line") == edit_line(edit)), "wrong Rust failure")
            else:
                if edit.name == "comment-only":
                    allowed = ("equivalent",)
                binary = record.get("compiler", "")
                ch.require(re.fullmatch("[0-9a-f]{64}", binary) and binary != report["clean"]
                           and builds.get(binary, edit.name) == edit.name, "wrong compiler")
                builds[binary] = edit.name
            ch.require(result == record["result"] and result in allowed, "unresolved edit " + edit.name)
        print(name, batch["totals"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("run", "verify"))
    cli.add_argument("path", type=Path)
    args = cli.parse_args()
    if args.action == "run":
        measure(args.path)
    else:
        verify(args.path)
