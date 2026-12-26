import Lean
import ThorLocalSource
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (name, defn) in env.constants do
    if name.getPrefix == `ThorFrontGrammar || name.getPrefix == `ThorLocalSource then
      if let .inductInfo info := defn then
        if !(isStructure env name) then
          IO.println s!"{name} {info.ctors}"
