import ThorElabClient
import ThorContracts

/- A use refers to the resolved binding, the actual region reached through
   it and the outstanding loans at this program point. Permissions belong
   to routes, generations to objects. Neither replaces the other. -/
namespace ThorPermitAccess
open ThorLocalAccess
open ThorTyped (Site)
open ThorRegions (Ref Heap Valid header header_exact)
open ThorElabFields (Struct lookup compile schema derived)
set_option maxHeartbeats 2000000

abbrev Shapes := ThorFrontInfer.Ty → Option Struct
def fields (target : Bool) (types : Shapes) : LayoutOf := fun t name => do
  let s ← types t
  let p ← lookup (if target then (compile s).2 else schema s) name
  return p.field.ty

theorem layout (types) : fields true types = fields false types := by
  funext t n
  simp [fields,derived]

inductive Reason where
  | missing | frozen | expired | readOnly | borrowed | worker | effect
  | owned | duplicate | outstanding | contract | target | invalid
  deriving DecidableEq, Repr

structure Error where
  site : Site
  origin : Site
  reason : Reason
  deriving DecidableEq, Repr

inductive Source where
  | local | input | ambient
  deriving DecidableEq, Repr

structure Use where
  atSite : Site
  declaration : Site
  cell : Cell
  parts : List Part
  kind : UseKind
  source : Source
  ref : Ref
  loans : List (Nat × Bool) := []
  workers : List VetWorkers.Job := []

def Mode (pureFn : Bool) (s : Source) (w : Bool) : Prop :=
  pureFn → s = .local ∨ (s = .input ∧ w = false)

def inspect (pureFn : Bool) (l : LayoutOf) (h : Heap) (u : Use) : Option Error :=
  let err := fun why => some (Error.mk u.atSite u.declaration why)
  match locate l u.cell.ty u.parts with
  | none => err .missing
  | some (_,ty) =>
    let w := (demand ty u.kind).isSome
    if !allows l u.cell u.parts u.kind then err .frozen
    else if pureFn && (u.source == .ambient || (u.source == .input && w)) then err .effect
    else if !header h u.ref then err .expired
    else if w && !u.ref.writable then err .readOnly
    else if u.loans.any (fun loan => loan.1 == u.ref.slot && (loan.2 || w)) then err .borrowed
    else if !VetWorkers.allows u.ref.slot w u.workers then err .worker
    else none

def Lawful (pureFn : Bool) (l : LayoutOf) (h : Heap) (u : Use) : Prop :=
  ∃ p t, Located l u.cell.ty u.parts p t ∧
    (∀ q, demand t u.kind = some q →
      ¬ Restricted u.cell.flow (p ++ q) ∧ headerOK u.cell.flow (p ++ q)) ∧
    let w := (demand t u.kind).isSome
    Mode pureFn u.source w ∧ Valid h u.ref ∧ (w → u.ref.writable) ∧
    (∀ loan ∈ u.loans, loan.1 = u.ref.slot → loan.2 = false ∧ w = false) ∧
    ∀ job ∈ u.workers, job.origin = u.ref.slot → job.joined = false →
      job.writes = false ∧ w = false

theorem exact (pureFn l h u) : inspect pureFn l h u = none ↔ Lawful pureFn l h u := by
  unfold inspect Lawful
  simp only [← location]
  cases loc : locate l u.cell.ty u.parts with
  | none => simp
  | some pt =>
    obtain ⟨p,t⟩ := pt
    have mode (s : Source) (w : Bool) :
        (pureFn && (s == .ambient || (s == .input && w))) = false ↔ Mode pureFn s w := by
      cases pureFn <;> cases s <;> cases w <;> simp [Mode]
    have choice (b : Bool) (e : Error) (v : Option Error) :
        (if b then some e else v) = none ↔ b = false ∧ v = none := by cases b <;> simp
    simp only [Option.some.injEq,Prod.mk.injEq,allows,loc,choice,mode]
    cases d : demand t u.kind <;>
      simp [d,writable,← exactPath, List.any_eq_false, and_assoc,header_exact,VetWorkers.allows_iff]

theorem lowered (types pureFn h u) :
    inspect pureFn (fields true types) h u = none ↔
      Lawful pureFn (fields false types) h u := by rw [layout,exact]

theorem reject {pureFn l h u} (bad : ¬ Lawful pureFn l h u) :
    ∃ why, inspect pureFn l h u = some ⟨u.atSite,u.declaration,why⟩ := by
  have no := mt (exact ..).mp bad
  unfold inspect at *
  dsimp only at *
  split at * <;> repeat' first | split at * | exact ⟨_,rfl⟩ | contradiction

theorem stale {pureFn l h u} (live : Valid h u.ref) (replacement) :
    ∃ why, inspect pureFn l (ThorRegions.replace h u.ref.slot replacement) u =
      some ⟨u.atSite,u.declaration,why⟩ := by
  apply reject
  rintro ⟨_,_,_,_,_,valid,_⟩
  exact ThorRegions.expires live replacement valid

end ThorPermitAccess
