import P3GeneralService
import P3GeneralLifetime

namespace Production.Standard.General.Services.Zip
open PartC Lifetime
set_option autoImplicit false

-- Bind the already evaluated slice descriptors, never expressions.
-- The optional row is the one selected by native soa_zip type checking.
-- Match by direct field name for a named call, by position otherwise.
def bind {α : Type} (row : Option (List String)) (args : List (Option String × α)) :
    Option (List (String × α)) := do
  guard (!args.isEmpty)
  if args.all (fun a => a.1.isNone) then
    let names := row.getD (args.zipIdx.map fun a => "_" ++ toString a.2)
    guard (names.length == args.length)
    return names.zip (args.map Prod.snd)
  let supplied ← args.mapM fun (n,c) => n.map (fun x => (x,c))
  let names := supplied.map Prod.fst
  let dest := row.getD names
  guard (names.all (fun x => !x.isEmpty && x != "_"))
  guard (names.Nodup ∧ dest.Nodup ∧ dest.length = names.length)
  dest.mapM fun x => (supplied.lookup x).map fun c => (x,c)

-- Keep the entire access path, not just its bytes or the declared
-- slice type. A nil slice has no backing to borrow, even at length 0.
structure Column where
  element : Ground
  count : Nat
  stride : Nat
  backing : Option AccessPath

def narrow (home : Slot) (n : Nat) (c : Column) : Option Column := do
  guard (n ≤ c.count)
  match c.backing with
  | none =>
    guard (c.count == 0)
    return c
  | some p =>
    let b ← p.borrow home [] 0 (n * c.stride) p.allocation.mutable
    return {c with count := n, backing := some b}

def view (home : Slot) (row : Option (List (String × Ground)))
    (args : List (Option String × Column)) (columns : List (String × Column)) : Prop :=
  ∃ initial first rest,
    bind (row.map (List.map Prod.fst)) args = some initial ∧
    initial = first :: rest ∧
    (∀ fs, row = some fs → initial.map (fun (name,c) => (name,c.element)) = fs) ∧
    let n := rest.foldl (fun m pair => min m pair.2.count) first.2.count
    initial.mapM (fun (x,c) => (narrow home n c).map fun v => (x,v)) = some columns

theorem captures {home n c d a} (src : c.backing = some a) (cut : narrow home n c = some d)
    (h : Heap) :
    ∃ b, d.backing = some b ∧ d.count = n ∧ d.element = c.element ∧
      b.epoch = a.epoch ∧ (b.current h ↔ a.current h) ∧ ¬b.release h ∧
      b.path = a.path ∧ b.allocation.mutable = a.allocation.mutable ∧ b.descends a.localSlot := by
  simp only [narrow,src,guard] at cut
  split at cut
  · obtain ⟨_,_,cut⟩ := Option.bind_eq_some_iff.mp cut
    obtain ⟨b,loan,done⟩ := Option.bind_eq_some_iff.mp cut
    cases done
    obtain ⟨epoch,current,borrowed⟩ := projected loan h
    obtain ⟨w,access,rfl⟩ := Option.map_eq_some_iff.mp loan
    have perm : w.mutable = a.allocation.mutable := by
      unfold Window.project at access
      split at access
      · cases access; rfl
      · contradiction
    exact ⟨_,rfl,rfl,rfl,epoch,current,borrowed,List.append_nil _,perm,
      Or.inr List.mem_cons_self⟩
  · contradiction

end Production.Standard.General.Services.Zip
