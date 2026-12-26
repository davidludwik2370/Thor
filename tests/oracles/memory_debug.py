"""Expected memory policy matrix for the native compiler."""
from dataclasses import dataclass
import sys
from .frontend import ThorError

@dataclass
class MemoryDebug:
    tracking: str
    address: bool
    extra_flags: list

    @classmethod
    def select(cls, command, flags, tracking="auto", no_sanitize=False, *, platform=None):
        platform = sys.platform if platform is None else platform
        target = next((f.split(":", 1)[1] for f in flags if f.startswith("-target:")), "")
        native = platform == "darwin" and (not target or target.startswith("darwin_"))
        debug = "-debug" in flags
        test = command == "test" or "-build-mode:test" in flags
        mode = next((f.split(":", 1)[1] for f in flags if f.startswith("-build-mode:")), "exe")
        executable = command in {"build", "run", "test"} and mode in {"exe", "test"} and "-no-entry-point" not in flags
        if tracking == "auto":
            tracking = "basic" if native and debug and executable and not test else "off"
        if tracking != "off" and (not native or not executable or test):
            raise ThorError("Automatic allocation tracking currently supports native macOS executables. "
                            "Tests use Odin's per-test tracker; use --track-allocations=off here.")
        if tracking == "trace" and not debug:
            raise ThorError("--track-allocations=trace requires -debug for allocation call stacks")
        extra = []
        explicit_sanitizer = any(f.startswith("-sanitize:") for f in flags)
        automatic = native and debug and executable and not no_sanitize and not explicit_sanitizer
        if automatic:
            extra.append("-sanitize:address")
        address = native and executable and (automatic or "-sanitize:address" in flags)
        if address and not any(f in flags for f in ("-use-single-module", "-use-separate-modules")):
            extra.append("-use-single-module")
        return cls(tracking, address, extra)

    @property
    def enabled(self):
        return self.tracking != "off" or self.address
