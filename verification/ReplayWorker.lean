/- Test-only Lean frontend for generated Replay.lean files. Only the imports
   of the previous request can survive. Never reuse command elaboration. -/
import Lean.Elab.Frontend

open Lean

def main (args : List String) : IO Unit := do
  let [logPath] := args | throw (IO.userError "expected output path")
  initSearchPath (← findSysroot)
  let base ← searchPathRef.get
  let input ← IO.getStdin
  let output ← IO.getStdout
  let opts := Lean.internal.cmdlineSnapshots.set (Elab.async.set (warningAsError.set {} true) true) true
  let mut header := none
  let mut previous := ""
  repeat
    let request ← input.getLine
    if request.isEmpty then break
    let root := request.trimAsciiEnd.toString
    let path := root ++ "/Replay.lean"
    if root != previous then header := none
    previous := root
    searchPathRef.set (⟨root⟩ :: base)
    let text ← IO.FS.readFile path
    let inputCtx := Parser.mkInputContext text path
    -- The same initializer and frontend entry as Lean.Elab.runFrontend.
    unsafe Lean.enableInitializersExecution
    let old := header
    let (ok, next) ← IO.FS.withFile logPath .write fun log => do
      IO.withStdout (IO.FS.Stream.ofHandle log) do
        let snap ← Language.Lean.process (fun stx => pure (.ok {
          mainModuleName := `Replay, isModule := stx.isModule, imports := stx.imports, opts
        })) old { inputCtx with }
        let errors ← (Language.toSnapshotTree snap).runAndReport opts false {}
        let ok := !errors && (Language.Lean.waitForFinalCmdState? snap).isSome
        log.flush
        return (ok, if ok then some (Language.Lean.truncateToHeader snap) else none)
    header := next
    output.putStr (if ok then "0" else "1")
    output.flush
