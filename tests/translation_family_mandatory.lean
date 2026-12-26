import ThorFamilyReview

open ThorScalar (File ascii admissible text)
open ThorFamilyRegistry (o)
open ThorFamilyReader (file)
open ThorFamilyParse (raw)
open ThorSemanticProgram (Query requests selected gate scan)
open ThorSemanticSites (openFile directWrites locked)
open ThorSemanticEffects (project decidePaths)
set_option maxRecDepth 64000
set_option maxHeartbeats 50000000

-- None of the entry points can require a prior scan, typed packet or replay.
example {lib f} (ok : admissible lib f) :
    requests (file lib f) = [.writes, .pureBody (o lib)] := ThorFamilyRequests.exactList ok

example {lib f} (ok : admissible lib f) :
    ∀ r ∈ (ThorFamilySelection.expected lib f).rows, locked (file lib f) r.decl = true :=
  ThorFamilyReviewBody.immutable ok

example {lib f} (ok : admissible lib f) :
    scan "pilot.thor" (raw lib f) = some (.ok ()) := ThorFamilyReview.fromBytes ok

example {lib f} (ok : admissible lib f) (q : Query) (hq : q ∈ [.writes, .pureBody (o lib)])
    {α : Type} (emit : ThorSemanticSites.File → α) :
    gate "pilot.thor" (raw lib f) q emit = some (.ok (emit (file lib f))) := by
  rw [← ThorFamilyRequests.exactList ok] at hq
  exact ThorFamilyReview.gated ok emit q hq

example {lib f} (ok : admissible lib f) :
    ∃ g, ThorPermitFlow.run {} (ThorPermitFlow.schedule (ThorFamilyReviewBody.result lib f) [])
        = some g ∧ ThorPermitOwners.Good g.stock ∧
        ThorPermitFlow.Closed (ThorSemanticEffects.context false) g ⟨false,[],[]⟩ :=
  ThorFamilyReviewBody.closed ok

-- An arbitrary procedure with a call initializer cannot use the scalar
-- summary, regardless of where that declaration occurs in the block.
example {u : ThorSemanticSites.File} {i b d v}
    (body : ThorFrontResolve.edge u.l i "body" = some b)
    (stmt : d ∈ ThorSemanticSites.children u b) (decl : ThorSemanticSites.kind u d = "Declaration")
    (values : ThorSemanticSites.group u d "values" = some [v])
    (call : ThorSemanticSites.kind u v = "Call") :
    ThorSemanticArithmetic.plan u i = none :=
  ThorFamilyReviewChain.rejectCall body stmt decl values call

def fixture (lib : Bool) : File :=
  ⟨ascii (if lib then "contract" else "main"),ascii "export",ascii "contract",
   [⟨ascii "X",ascii "0",43⟩,⟨ascii "x",ascii "999999999",45⟩,⟨ascii "type_of",ascii "1",42⟩]⟩

def exercise (lib : Bool) (f : File) : IO Unit := do
  unless admissible lib f do throw <| IO.userError "invalid fixture"
  let bs := (text .thor lib f).map UInt8.toNat
  let some u := openFile "pilot.thor" bs | throw <| IO.userError "open failed"
  let [.writes,.pureBody p] := requests u | throw <| IO.userError "changed requests"
  unless p == (if lib then 5 else 3) && (directWrites u).isEmpty &&
      !(List.range u.w.length).any (ThorSemanticProgram.marked u) do
    throw <| IO.userError "wrong owner or unexpected effects"
  let some plan := ThorSemanticArithmetic.plan u p | throw <| IO.userError "no scalar plan"
  unless plan.rows.length == f.steps.length && plan.rows.all (fun r => locked u r.decl) do
    throw <| IO.userError "unmarked local"
  let some (c,[.leave atSite ⟨false,[],[]⟩]) := project u p | throw <| IO.userError "bad path"
  unless atSite == ThorSemanticSites.site u plan.last &&
      (decidePaths c [ThorFamilyReviewBody.result lib f]).isNone do
    throw <| IO.userError "wrong exit"
  for q in requests u do
    let some (.ok count) := gate "pilot.thor" bs q (fun v => v.w.length) |
      throw <| IO.userError "review stopped"
    unless count == u.w.length do throw <| IO.userError "different wire"
  let some (.ok ()) := scan "pilot.thor" bs | throw <| IO.userError "aggregate review stopped"
  unless (selected u (.pureBody (p+1))).isNone do throw <| IO.userError "wrong procedure passed"
  unless lib do
    let q := ThorFamilyProcedures.main f + 2
    unless (selected u (.pureBody q)).isNone do throw <| IO.userError "impure main was reviewed as fn"

#eval show IO Unit from do
  for lib in [false,true] do
    let f := fixture lib
    exercise lib f
    exercise lib {f with symbol := ascii "contract", param := ascii "export"}
    for n in [1,2,4,9,32,65,129] do
      exercise lib {f with param := ascii "x", steps := (List.range n).map fun i =>
        ⟨if i == 0 then ascii "contract" else ascii ("v_" ++ toString i),
          ascii (toString i), ([42,43,45] : List UInt8)[i%3]!⟩}

-- Exercise every insertion point, including the first and last
-- declaration. An immutable declaration with a call is also excluded.
#eval show IO Unit from do
  for lib in [false,true] do
    let f := fixture lib
    let src := String.ofList ((text .thor lib f).map (Char.ofNat ∘ UInt8.toNat))
    for marker in ["    X :>", "    x :>", "    type_of :>", "    type_of\n"] do
      for op in [":=",":>","~:="] do
        let changed := src.replace marker ("    owner " ++ op ++ " make([]int, 3)\n" ++ marker)
        let bs := changed.toList.map Char.toNat
        let some u := openFile "pilot.thor" bs | throw <| IO.userError "lost input"
        let [.writes,.pureBody p] := requests u | throw <| IO.userError "lost pure check"
        if (ThorSemanticArithmetic.plan u p).isSome then throw <| IO.userError "skipped call"
        if let some (.ok _) := gate "pilot.thor" bs (.pureBody p) (fun _ => ()) then
          throw <| IO.userError "unexpected authorization"
