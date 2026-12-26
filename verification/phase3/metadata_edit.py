"""Compare actual program output across a source-location-sensitive vet edit."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
THOR = HERE.parents[1] / "thor"
CASES = HERE / "fixtures" / "metadata_edit"
PROFILES = ((), ("-disable-assert",),
            ("-disable-assert", "-no-bounds-check", "-no-type-assert", "-o:speed"))


def observe(flags):
    with tempfile.TemporaryDirectory(prefix="phase3-metadata-") as folder:
        root = Path(folder)
        path = root / "main.thor"
        before = (CASES / "before.thor").read_bytes()
        path.write_bytes(before)

        def invoke(*args):
            result = subprocess.run([THOR, *args], cwd=root, timeout=90, text=True,
                                    capture_output=True)
            if result.returncode:
                raise RuntimeError(f"{args!r} failed ({result.returncode}) {result.stderr}")
            return result

        prior = invoke("run", *flags)
        if prior.stdout != "6\n7\n" or path.read_bytes() != before:
            raise ValueError(f"Unexpected pre-edit behavior for {flags!r}: {prior.stdout!r}")
        invoke("vet", "--apply")
        edited = path.read_bytes()
        after = invoke("run", *flags)
        if path.read_bytes() != edited:
            raise ValueError("Running the new snapshot changed the source")
        invoke("vet", "--apply")
        if path.read_bytes() != edited:
            raise ValueError("The second edit was not stable")
        return prior.stdout, after.stdout, edited


if __name__ == "__main__":
    mismatches = 0
    for profile in PROFILES:
        first, second, _ = observe(profile)
        print(f"{profile or 'checked'} {first!r} -> {second!r}")
        if first != second:
            mismatches += 1
    raise SystemExit(int(bool(mismatches)))
