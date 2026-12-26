import P3GeneralSourceTypes
import P3GeneralSourceCalls

namespace Production.Standard.General.Source.Raw
open PartC (Platform Callee)
open Sequence.Fold
set_option autoImplicit false

def ordinaryHead (h : Linking.Head Ground) :=
  !h.pureFn && h.convention == "odin" && h.inputs.isEmpty && h.outputs.isEmpty

-- One signature judgment for the entry and for a call to any other
-- declaration. A name and an empty parameter list alone do not suffice.
def executable (s : Universe) (a : Catalog.Answers) (dir : String) : Option Callee := do
  let k ← mainKey s a dir
  let h ← Types.signature s a k.1
  guard (h.key == k && ordinaryHead h)
  return k

theorem mainOrigin {s a dir k} (ok : executable s a dir = some k) :
    mainKey s a dir = some k ∧ Types.signature s a k.1 = some ⟨k,false,"odin",[],[]⟩ := by
  simp only [executable,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨k,selected,⟨key,fn,conv,ins,outs⟩,hit,_,usual,rfl⟩ := ok
  simp [guard,ordinaryHead] at usual
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := usual
  exact ⟨selected,hit⟩

-- The prepared root records the requested directory and the effective
-- file selection. Do not use the first dependency encountered by the walk.
def entry (i : Origins.Prepared) (s : Universe) (a : Catalog.Answers) : Option Callee := do
  guard (Requests.executable i.command)
  executable s a (← i.entries.head?).dir

theorem sameEntry {i j s a} (same : Requests.Same i j) :
    entry i s a = entry j s a := by
  have es := congrArg Origins.Prepared.entries same.2.2
  change i.entries = j.entries at es
  simp [entry,same.1,same.2.1,es]

noncomputable def originalEntry (w : ThorShipReads.World) (p : Platform)
    (i : Origins.Prepared) (a : Catalog.Answers) := do
  let s ← collect w p i
  return (s,← entry i s a)

theorem sameCollection (w : ThorShipReads.World) (p : Platform) {i j}
    (same : Requests.Same i j) : collect w p i = collect w p j := by
  unfold collect
  rw [sameRequest w p same]
  simp only [assemble,Requests.key,same.1,same.2.1,ite_true,same.2.2]

theorem sameStart (w : ThorShipReads.World) (p : Platform) {i j}
    (same : Requests.Same i j) (a : Catalog.Answers) :
    originalEntry w p i a = originalEntry w p j a := by
  unfold originalEntry
  rw [sameCollection w p same]
  simp only [sameEntry same]

end Production.Standard.General.Source.Raw

namespace Production.Standard.General.Source.Equations
open PartC Control
set_option autoImplicit false
variable {α : Type} {files : List Frontend.Unit} {cmd : Argv.Command}

def entryHead (d : Procedure α files cmd) :=
  Raw.ordinaryHead d.head

-- Runtime call boundary for an ordinary executable. Initialization
-- and finalization surround this call. A library invoke is a different
-- context. Resolving the entry alone does not admit a program.
def enterMain (root : Callee) : Term α :=
  .bind (.call root root.1 []) fun out =>
    if out.isEmpty then skip else Resolved.malformed "main returned values"

noncomputable def mainCall (ds : Bodies α files cmd) (k : Callee) :
    Option (Term α) := do
  let [d] := matching ds k | none
  guard (entryHead d)
  return enterMain k

theorem starts {ds : Bodies α files cmd} {k term}
    (ok : mainCall ds k = some term) :
    term = enterMain k ∧ ∃ d, matching ds k = [d] ∧ entryHead d ∧
      ∀ n, (Linking.table (linked ds) k).map (fun b => b k.1 [] n) =
        meaning cmd (d.rules k.1 [] n) d.form ∧
        (meaning cmd (d.rules k.1 [] n) d.form).isSome := by
  unfold mainCall at ok
  split at ok
  · rename_i d eq
    simp [guard,Option.bind_eq_some_iff] at ok
    refine ⟨ok.2.symm,d,eq,ok.1,fun n => ?_⟩
    have empty : d.head.inputs = [] := by
      have good := ok.1
      simp [entryHead,Raw.ordinaryHead,and_assoc] at good
      exact good.2.2.1
    have hit : d.head.enter ([] : List α) n = some [] := by simp [Linking.Head.enter,empty]
    exact ⟨selected eq _ hit,by rw [d.called _ hit]; rfl⟩
  · contradiction

end Production.Standard.General.Source.Equations
