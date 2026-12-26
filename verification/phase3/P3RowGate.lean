import P3RowPaths

/- A malformed callee cannot be rescued by leaving it uncalled. This
   route requires complete discovery, a closed file and
   independently read helper bodies. A clean audit alone
   cannot establish a program's ABI or its runtime behavior. -/
namespace Production.Standard.Contracts.Rows
open PartC Packages
set_option autoImplicit false

def procedures (file : Page) : Option (List (String × Procedure)) := do
  let declarations := file.declarations
  let names := declarations.map Prod.fst
  guard (names.Nodup && !names.contains "append")
  let others := declarations.filter (·.1 != "main")
  others.mapM fun (name,d) => do
    let p ← Rows.read file.weight d
    guard (!(p.parameters ++ d.outcome.toList).contains "append")
    return (name,p)

def review (file : Page) : Option (List Cause) := do
  let ps ← procedures file
  guard (!ps.isEmpty)
  return (← ps.mapM (fun p => audit p.2)).flatten

end Production.Standard.Contracts.Rows
