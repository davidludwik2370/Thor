import P3VetConfiguration

/- Check the selected table and insertion site against the literal
   reviewed source tree. This checks syntax, not Rust execution. -/
namespace Production.Vetting.Configuration
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def quoteFlag (flag : String) := "\"" ++ flag ++ "\""

def tableText :=
  "fn covered_flag(flag: &str) -> bool {\n    matches!(\n        flag,\n        " ++
  String.intercalate "\n            | " (individual.map quoteFlag) ++
  "\n    ) || (!flag.starts_with(\"-define:ODIN_\") && flag.starts_with(\"-define:\"))\n" ++
  "        || [\n" ++
  String.join (families.map fun f => "            " ++ quoteFlag f ++ ",\n") ++
  "        ]\n        .iter()\n        .any(|prefix| flag.starts_with(prefix))\n}"

def entryText :=
  "    if project.frontend.test {\n" ++
  "        report.gap(Event::config(" ++ quoteFlag testMessage ++ "));\n    }\n" ++
  "    for flag in &project.options.flags {\n        if !covered_flag(flag) {\n" ++
  "            let reason = match flag.as_str() {\n" ++
  "                \"-no-bounds-check\" => " ++ quoteFlag bounds ++ ",\n" ++
  "                \"-no-entry-point\" => " ++ quoteFlag noEntry ++ ",\n" ++
  "                " ++ quoteFlag testMode ++ " => continue,\n" ++
  "                _ => " ++ quoteFlag other ++ ",\n" ++
  "            };\n            report.gap(Event::config(format!(\"{flag}: {reason}.\")));\n" ++
  "        }\n    }\n"

def portion (i j : Nat) :=
  String.Pos.Raw.extract ((Revision.sources.lookup "rust/src/memory_verdict.rs").getD "") ⟨i⟩ ⟨j⟩

-- Only the offsets are supplied by the revision. A changed table, message
-- or decision still has to match the independently specified text.
theorem installed :
    portion Revision.vetTableStart (Revision.vetTableStart + tableText.utf8ByteSize) = tableText ∧
    portion Revision.vetEntryStart (Revision.vetEntryStart + entryText.utf8ByteSize) = entryText := by
  decide +kernel

end Production.Vetting.Configuration
