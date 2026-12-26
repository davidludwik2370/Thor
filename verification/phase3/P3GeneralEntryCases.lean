import P3GeneralFoldFootprint
import P3GeneralParameterUseCases

namespace Production.Standard.General.Source.Sequence.Fold.Incoming.Tests
open PartC Application.Callable Lifetime
set_option autoImplicit false

def plain : Parts :=
  ⟨fun _ => none, fun _ => False, fun _ => False, fun _ => False, fun _ => none⟩

-- Every compatible implementation and nil are individually admissible,
-- whether or not a particular program invokes them.
theorem anyCallback {r p} (ok : Summarizes r p) (h : Header) (b : Functions.Body)
    (q : Flow.Config b.machine) (f : Linking.Formal Ground) {fn cc args rs key}
    (formal : f.param.type = .callable fn cc args rs)
    (valid : compatible p ⟨fn,cc,args,rs⟩ key) :
    argument r.layout p h b q f (r.layout.callback key) plain := by
  have typed : ∀ k, key = some k → (p.head k).isSome := by
    rintro k rfl
    obtain ⟨_,hit,_⟩ := valid
    simp [hit]
  obtain ⟨_,bytes,empty⟩ := ok.codec key typed
  refine ⟨?_,?_,?_⟩
  · rw [formal]
    exact ⟨bytes,⟨⟨key,rfl,valid⟩,empty,fun _ => id,fun _ => id,fun _ => rfl⟩,
      fun _ bad => False.elim bad⟩
  · refine ⟨?_,fun _ bad => False.elim bad⟩
    intro j off ref atJ
    simp [empty] at atJ
  · refine ⟨?_,fun _ bad => False.elim bad,fun _ bad => False.elim bad⟩
    intro t eq
    rw [formal] at eq
    contradiction

-- A selected field can hold an array of callbacks through a named
-- element type. A proof that accounts for only the first slot fails.
def cb := Ground.callable true "odin" [] []
def inner (k : Callee) :=
  Ground.aggregate "struct" [("items",.fixed 2 (.declared k)),("rows",.slice (.slice cb))]

theorem nestedCallback {ts : Layouts} {k} (nominal : ts k = some cb)
    {m : Image} {x} (complete : exactParts ts m (inner k) x) (i : Nat) (index : i < 2) :
    x.callbacks ⟨⟨true,"odin",[],[]⟩,m.payload [.field (m.field [] 0),.item i]⟩ :=
  included complete (.named (.item (.field (i := 0) .here (.inl rfl) rfl) index) nominal)

theorem rowHeader {ts : Layouts} {k} {m : Image} {x}
    (complete : exactParts ts m (inner k) x)
    (i : Nat) (index : i < m.elements [.field (m.field [] 1)]) :
    x.slices [.field (m.field [] 1),.backing,.item i,.backing] :=
  exposed complete (.row (.field (i := 1) .here (.inl rfl) rfl) index)

theorem noOmittedHeader (ts : Layouts) (k : Callee) (m : Image) :
    ¬exactParts ts m (inner k) plain := by
  intro h
  exact exposed h (.field (i := 1) .here (.inl rfl) rfl)

theorem arrayLimit {ts m n t r u}
    (found : Part ts m (.fixed n t) r u)
    (zero : n = 0) : r = [] ∧ u = .fixed n t := by
  induction found with
  | here => exact ⟨rfl,rfl⟩
  | item _ valid ih => cases ih.2; omega
  | native _ ok _ _ ih => cases ih.2; contradiction
  | _ => simp_all [bounded]

theorem inactiveUnion {ts m fs r u}
    (found : Part ts m (.aggregate "union" fs) r u)
    (empty : m.variant [] = none) : r = [] ∧ u = .aggregate "union" fs := by
  induction found with
  | here => exact ⟨rfl,rfl⟩
  | field _ selected _ ih => simp_all
  | native _ ok _ _ ih => cases ih.2; contradiction
  | _ => simp_all [bounded]

theorem cannotHideTarget {l : Layout} {p s v x k} (nominal : l.types k = some cb)
    (ok : encoded l p s (inner k) v x) :
    let m := l.image s (inner k) v
    target l p ⟨⟨true,"odin",[],[]⟩,m.payload [.field (m.field [] 0),.item 1]⟩ :=
  ok.2.2 _ (nestedCallback nominal ok.2.1.2.2.2 1 (by decide))

theorem noMissingOrigin {heap v x off ref} {j : Nat} (present : v.references[j]? = some (off,ref))
    (lost : ∀ a, x.backing a → a.path.allocation.base ≠ ref) : ¬located heap v x := by
  intro ok
  obtain ⟨a,seen,_,same⟩ := ok.1 j off ref present
  exact lost a seen same

theorem explicitMutable {facts k f b q x elem}
    (slice : f.param.type = .slice elem) (must : f.param.permission = .writable)
    (locked : x.grants [.backing] ≠ none) : ¬access facts k f b q x := by
  intro ok
  have allowed := ok.2.1 _ (ok.1 _ slice)
  unfold ParameterUse.permitted at allowed
  rw [must] at allowed
  exact locked allowed

-- Argument := caller.record.items. The caller's absolute path contains
-- a field that the formal slice does not have. Looking it up again in
-- the projected permission table would incorrectly skip the check.
def nestedBacking (p : AccessPath) (field : Site) : Backing :=
  ⟨[0,0],[.backing],{p with path := [.field field,.backing]}⟩

theorem nestedField (p : AccessPath) (field : Site) (locked : p.allocation.mutable = false) :
    let a := nestedBacking p field
    let x := {plain with slices := fun (r : Route) => r = [Projection.backing]}
    ¬x.slices a.path.path ∧ ¬permits x a ∧
    permits {x with grants := fun _ => some field} a := by
  simp [nestedBacking,permits,plain,locked]

theorem distinctPaths (p : AccessPath) (field other : Site) (diff : field ≠ other)
    (locked : p.allocation.mutable = false) :
    let a := nestedBacking p field
    let rights : General.Authority := fun r =>
      if r = [.field other,.backing] then some other else none
    let x := {plain with slices := fun (r : Route) => r = [Projection.backing]}
    ¬permits {x with grants := rights.below [.field field]} a ∧
      permits {x with grants := rights.below [.field other]} a := by
  simp [nestedBacking,permits,locked,Authority.below,diff]

theorem staleUnseen {b q a} (moved : ¬a.current q.1) : ¬live b q False a :=
  fun ok => moved ((ok.resolve_right (fun alt => alt.1)).1)

theorem conditionalTake {h xs x d test}
    (take : d.clause.kind = .take) (_conditional : d.clause.test = some test)
    (loan : ¬ x.path.release h) : ¬requires h xs x d := by
  rintro ⟨_,_,given⟩
  rw [take] at given
  exact loan given.1

theorem noExtraSeparation (heap h xs) : accepts heap h xs none := trivial

theorem literalSize (r : Representation Ground) (v : Value) :
    width (.native "string") r v := .inl (by decide)

theorem writerRejected {r p k h f route}
    (found : p.head k = some h) (declared : f ∈ h.inputs)
    (ro : f.param.permission = .readOnly)
    (need : NeedsWrite p.permissions.uses ⟨k,f.binder,route⟩) : ¬Summarizes r p :=
  fun ok => ok.readOnly k h found f declared ro route need

theorem badClauses {r p k api terms}
    (declared : r.clauses k = some (api,terms))
    (bad : Contracts.resolve api terms = none) : ¬Summarizes r p := by
  intro ok
  obtain ⟨s,hit⟩ := (ok.annotations k api terms declared).1
  rw [bad] at hit
  contradiction

theorem cannotSkip {r p} (ok : Summarizes r p) {k h b q}
    (chosen : p.head k = some h) (seen : p.body k = some b)
    (legal : Entry r.layout (r.clauses k) r.project p h b q) (missing : ¬b.inputs q) : False :=
  missing ((entireDomain ok chosen seen q).mpr legal)

end Production.Standard.General.Source.Sequence.Fold.Incoming.Tests

