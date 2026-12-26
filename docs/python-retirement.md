# Python compiler retirement

`thor` and `thor-rust` run the native Rust compiler. The Python compiler,
its launcher and its separate test mode have been removed. The Git tag
`python-reference-2026-11-21` preserves the historical implementation
along with its matching frontend and tests.

## Development

Python still runs development scripts and regression tests. Build the native
compiler and run the maintained suite from the repository root.

```sh
python3 tools/build_compiler.py
THOR_TEST_PREBUILT=1 python3 tools/test_compiler.py
```

The small helpers in [tests/oracles](../tests/oracles) supply expected values,
read frontend data and inspect artifacts for native tests. They have no
compiler entry point. Add new compiler behavior to [Rust](../rust/src) and
exercise it through the native command.
