import P3GeneralRecords

/- A pure result is delivered after evaluation. Traverse headers in
   layout order. Transfer the first complete owner and copy each later
   occurrence into independent storage. This step is absent on ordinary
   record copies, procedure returns and projections. -/
namespace Production.Standard.General.Resolved.Core.Promotion
open PartC Control
set_option autoImplicit false

abbrev Slot := Nat × Calls.Ty

def layout (c : Calls.Catalogue) : Nat → Calls.Shape → Option (List Slot)
  | 0,_ => none
  | k+1,shape => do
    let groups ← (← Records.fields c shape).mapM fun f => do
      guard (Records.embedded f.ty).isNone
      match f.ty with
      | .slice | .info .text => return [(f.offset,f.ty)]
      | .record t => return (← layout c k t).map fun (i,u) => (f.offset+i,u)
      | _ => return []
    return groups.flatten

def header (v : Value) (slot : Slot) : Option (Option Window) := do
  let (i,t) := slot
  guard (i + t.width ≤ v.bits.length)
  let raw := Production.bytesAt 8 v i t.width t.native
  match ← Rights.read t raw with
  | .textOwner w | .view w =>
    if !Rights.marked raw then
      guard (w.base = ⟨0,0,0⟩ ∧ w.size = 0)
      return none
    guard (w.base.offset == 0)
    return some (Rights.permission raw w)
  | .record _ =>
    guard (raw = Text.vacant)
    return none
  | _ => none

def rewrite (v : Value) (s : Slot) (w : Window) : Option Value := do
  let d := if s.2 == .slice then Calls.Datum.view w else .textOwner w
  let raw ← Rights.encode d
  guard (raw.bits.length == s.2.width && raw.ty == s.2.native &&
    s.1 + raw.bits.length ≤ v.bits.length)
  return Production.overwrite 8 v s.1 raw

def deliver (p : Site) (v : Value) (seen : List Ref) : List Slot → Code
  | [] => values [.data (.record v)]
  | s::ss =>
    match header v s with
    | none => malformed "pure result without complete ownership"
    | some none => deliver p v seen ss
    | some (some w) =>
      if !seen.contains w.base then deliver p v (w.base::seen) ss else
        let tag := if s.2 == .slice then "int-array" else "string"
        .action (.load p w 0 w.size tag fun payload =>
          .fresh fun n => .action (.allocate p n 0 payload fun dst =>
            match rewrite v s dst with
            | some next => deliver p next seen ss
            | none => malformed "pure result header"))

end Production.Standard.General.Resolved.Core.Promotion
