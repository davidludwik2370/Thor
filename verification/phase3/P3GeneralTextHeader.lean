import P3GeneralValues

/- Strings are values at the expression boundary. A native record
   contains a two-word header instead. Only the byte consumer loads
   through that header. Copying it neither reads nor owns its bytes. -/
namespace Production.Standard.General.Resolved.Core.Text
open PartC Control
set_option autoImplicit false

def inspect (p : Site) (v : Calls.Datum) (resume : Calls.Datum → Code) : Code :=
  match v with
  | .textOwner w => .action (.load p w 0 w.size "string" fun raw => resume (.record raw))
  | other => resume other

def vacant : Value := ⟨"string",List.replicate 16 0,[]⟩

-- A literal or compile-time value may be selected repeatedly at
-- the same initializer. Distinguish its contents as well as the site
-- and keep its immutable image outside the caller's lexical frame.
def key (p : Site) (raw : Value) : Callee := (p,[("<string>",raw)])

def prepare (p : Site) (t : Calls.Ty) (v : Calls.Datum) (next : Calls.Datum → Code) : Code :=
  if t != .info .text then next v else
  match v with
  | .textOwner w => next (.textOwner w)
  | .record raw =>
    if raw.ty != "string" || !raw.references.isEmpty || !raw.bits.all (· < 256) then
      malformed "string bytes"
    else if raw.bits.isEmpty then next (.record vacant)
    else .readOnly (key p raw) raw fun w => next (.textOwner w)
  | _ => malformed "string value"

-- Check the complete header, including the pointer slot and count.
-- A missing relocation represents only the native zero string.
def readHeader (raw : Value) : Option Calls.Datum := do
  if raw = vacant then return Calls.textChunk []
  let [(0,r)] := raw.references | none
  let n := (Pilot.decode {raw with bits := raw.bits.drop 8}).toNat
  let d := Calls.Datum.textOwner ⟨r,n,false,none⟩
  guard (Calls.encode d = some raw)
  return d

def quoted (p : Site) (d : Calls.Datum) (next : String → Code) : Code :=
  inspect p d fun x =>
    match Fixed.render (.data x) with
    | some s => next s
    | none => malformed "string display"

end Production.Standard.General.Resolved.Core.Text
