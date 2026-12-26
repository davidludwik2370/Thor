import P3GeneralCallPacks

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime Linking
set_option autoImplicit false

def outputSlot (d : Profile) (n : Nat) (r : Result Ground) : Slot :=
  slot ((label d r).binder,d.head.key.2) false n

-- Give each returned slice its own identity. All copies in the
-- caller keep this identity in their ancestry for the loan judgment.
def publish (d : Profile) (n : Nat) (vs : List Datum) : Option (List Datum) :=
  if d.head.outputs.length = vs.length then
    some ((d.head.outputs.zip vs).map fun (r,v) => rebind (outputSlot d n r) false v)
  else none

theorem published {d : Profile} {n raw vs} (ok : publish d n raw = some vs) :
    vs.map typeOf = raw.map typeOf ∧ vs.length = d.head.outputs.length ∧
    ∀ v ∈ vs, ∀ a, location v = some a →
      ∃ r x, (r,x) ∈ d.head.outputs.zip raw ∧ a.localSlot = outputSlot d n r ∧
        ∃ b, location x = some b ∧ a.allocation = b.allocation ∧ a.epoch = b.epoch ∧
          a.lineage = b.localSlot :: b.lineage := by
  unfold publish at ok
  split at ok
  · rename_i count
    cases ok
    constructor
    · rw [List.map_map]
      have same : (fun e : Result Ground × Datum =>
          typeOf (rebind (outputSlot d n e.1) false e.2)) = typeOf ∘ Prod.snd := by
        funext e
        rcases e with ⟨r,v⟩
        cases v <;> rfl
      simp only [Function.comp_def] at *
      rw [same]
      change List.map (typeOf ∘ Prod.snd) _ = _
      rw [← List.map_map,List.map_snd_zip (Nat.le_of_eq count.symm)]
    refine ⟨by simp [count],?_⟩
    intro v mem a atV
    obtain ⟨⟨r,x⟩,inside,rfl⟩ := List.mem_map.mp mem
    cases x <;> try contradiction
    case slice t m y =>
      cases atV
      refine ⟨r,_,inside,rfl,route y,rfl,?_,rfl,rfl⟩
      simp [route,bindRef,Located.capture,Authority.restrict]
  · contradiction

def resumeResult (d : Profile) (n : Nat) : Exit Datum → Term Datum
  | .normal vs => match publish d n vs with
    | some out => values out
    | none => Resolved.malformed "unmatched result count"
  | .ret p vs => match publish d n vs with
    | some out => .finish (.ret p out)
    | none => Resolved.malformed "unmatched result count"
  | other => .finish other

abbrev Procedure := Site → List (Slot × Datum) → Nat → Term Datum

def define (d : Profile) (body : Procedure) : Definition Datum Ground where
  header := d.head
  eval p xs n := .handle (body p (xs.map (fun x => (x.storage,formal x))) n) (resumeResult d n)

theorem afterDefers {d : Profile} {body : Procedure} {p : Project Datum}
    {site locals n h xs atReturn raw k last vs}
    (run : Runs p (body site (locals.map fun x : Local => (x.storage,formal x)) n)
        h (n+1) xs (.ret atReturn raw) k last)
    (ok : publish d n raw = some vs) :
    Runs p ((define d body).eval site locals n) h (n+1) xs (.ret atReturn vs) k last := by
  have done : Runs p (resumeResult d n (.ret atReturn raw)) k last [] (.ret atReturn vs) k last := by
    simp only [resumeResult,ok]
    exact Control.finish _ _ _
  simpa [define] using Control.handle run done

end Production.Standard.General.History.SourcePlace.Calls
