import P3Remap
import P3ReportPolicy

/- The reviewed adapter derives the actual reply. The process boundary
   receives the resolved tool bytes, cwd, exact command, visible files and
   invocation number. It cannot consult the expected Thor verdict, edit
   the source map, or return a replacement generated program. -/
namespace Production.Delivery.Child
open PartC Routing
open ThorInput (Bytes)
open ThorShipCall (Call)
open Production.Standard.Provision (binary)
set_option autoImplicit false

structure Services where
  inputs : Platform → Bundle → Flags.Inputs
  launch : Bytes → Platform → Nat → String → Call → Tree → Option Capture
  project : Attempt → Nat → Bundle → Decl.Project
  parser : Decl.Missing
  sources : Attempt → Bundle → Report.Sources

def Services.declarations (s : Services) (a : Attempt) (n : Nat) (b : Bundle) :=
  Decl.index s.parser (s.project a n b) b

-- The service cannot choose a final list after seeing the capture.
-- This projection covers the backend and source passes. Command options
-- and the separate vet report enter after the last native launch.
def Services.batch (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle)
    (r : Capture) (doc : Output.Json) :=
  Report.collect (s.inputs a.platform b).raw c r b (s.declarations a n b) doc

def warningFlags (b : Bundle) (c : Call) :=
  ((parse b.flags).map (·.settings.flags)).getD c.2.1

def Services.diagnostics (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle)
    (r : Capture) (doc : Output.Json) : Findings :=
  Report.native (warningFlags b c)
    ((s.batch a n c b r doc).entries ++ (s.sources a b).entries)

def failed (why : String) : Feedback := ⟨.failed why,[]⟩

def reject (d : Findings) : Feedback := ⟨.rejected d.errors,d.other⟩

def repair (b : Bundle) (rows : List Row) (index : Index) : Option Bundle := do
  let errors := rows.filter fun r => r.kind == "error"
  guard (!errors.isEmpty)
  -- Even one unrecognized error blocks the entire rewrite.
  let sites ← errors.mapM (candidate b index)
  -- A do token is followed by its body, never removed at EOF.
  guard (sites.all fun l => l.wrap.all fun w =>
    w.token + 2 ≤ w.first && w.first ≤ l.start && l.stop ≤ w.last)
  let edits := patches sites
  let files ← fixFiles b edits
  return {b with files,origins := Remap.rebuild b edits}

theorem stable {b rows index updated} (patched : repair b rows index = some updated) :
    editable b updated ∧ ∃ sites, (rows.filter (·.kind == "error")).mapM (candidate b index) =
      some sites ∧ fixFiles b (patches sites) = some updated.files ∧
    updated.origins = Remap.rebuild b (patches sites) := by
  simp only [repair,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at patched
  obtain ⟨_,_,sites,decls,_,_,files,changed,rfl⟩ := patched
  exact ⟨⟨rfl,rfl,rfl,names changed⟩,sites,decls,changed,rfl⟩

def conclude (raw : Bool) (c : Call) (cap : Capture) (rows : List Row) (d : Findings)
    (fixup : Unit → Option Bundle) : Feedback :=
  match choose raw c cap rows with
  | .serial => ⟨.serial,[]⟩
  | .modules => ⟨.collision,[]⟩
  | .failed => failed "Odin process did not complete"
  | .finished =>
    if cap.status == .exit 0 then
      if d.errors.isEmpty then ⟨.accepted,d.other⟩ else reject d
    else if raw || strict c || fatal c then reject d
    else match fixup () with
      | some b => ⟨.edits b,d.other⟩
      | none => reject d

def document (c : Call) (r : Capture) :=
  Output.decode r.stderr (r.status == .exit 0) (reporting c)

def rows (c : Call) (r : Capture) := Output.rows (document c r)

def respond (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle)
    (cap : Capture) : Feedback :=
  let doc := document c cap
  let packet := Output.rows doc
  conclude (s.inputs a.platform b).raw c cap packet (s.diagnostics a n c b cap doc)
    (fun _ => repair b packet (s.declarations a n b))

def observe (s : Services) (a : Attempt) (n : Nat) (c : Call) (b : Bundle) : Feedback :=
  match parse b.flags, binary a.platform c.1 with
  | some image, some executable =>
    match s.launch executable a.platform n image.settings.cwd c (b.files ++ b.resources) with
    | some cap => respond s a n c b cap
    | none => failed "native launch failed"
  | _, _ => failed "missing Odin or invalid invocation"

def integration (s : Services) : Flags.Integration := ⟨s.inputs,observe s⟩

end Production.Delivery.Child
