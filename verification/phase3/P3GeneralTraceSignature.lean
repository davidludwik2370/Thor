import P3GeneralTraceExit

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Linking
set_option autoImplicit false

-- Compare a complete pack against the signature, retaining the
-- actual source type. Equal width, arity or ABI alone is insufficient.
def tag : Ground → Option Nat
  | .native "int" => some 0
  | .native "bool" => some 1
  | .slice (.native "int") => some 2
  | _ => none

def accepts : List Ground → List Datum → Bool
  | [],[] => true
  | t::ts,x::xs => (tag t).isSome && tag t == tag (typeOf x) && accepts ts xs
  | _,_ => false

def verify (d : Profile) (args results : List Datum) : Bool :=
  accepts (d.head.signature.arguments.map Parameter.type) args &&
  accepts d.head.signature.results results &&
  decide (d.head.inputs.map Formal.binder).Nodup &&
  decide ((d.head.outputs.map (label d)).map Contracts.Component.binder).Nodup

theorem kind {t u} (ok : (tag t).isSome) (same : tag t = tag u) : t = u := by
  let unpack : Nat → Ground := fun n => match n with
    | 0 => .native "int"
    | 1 => .native "bool"
    | _ => .slice (.native "int")
  have correct : ∀ v j, tag v = some j → v = unpack j := by
    intro v j yes
    unfold tag at yes
    split at yes <;> cases yes <;> rfl
  obtain ⟨j,valid⟩ := Option.isSome_iff_exists.mp ok
  exact (correct _ _ valid).trans (correct _ _ (same.symm.trans valid)).symm

theorem wholePack {ts vs} (ok : accepts ts vs) :
    vs.map typeOf = ts := by
  induction ts generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons ty ts ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ok
      rw [List.map_cons,ih ok.2,← kind ok.1.1 ok.1.2]

theorem fitted {d args results} (passed : verify d args results) : Fits d args results := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at passed
  exact ⟨wholePack passed.1.1.1,wholePack passed.1.1.2,passed.1.2,passed.2⟩

def choose (pkg : Package) (callee : Callee) : Option UnitDef :=
  match pkg.units.filter (fun u => decide (u.sig.head.key = callee)) with
  | [u] => some u
  | _ => none

theorem chosen {pkg target u} (hit : choose pkg target = some u) :
    Linking.resolve (modules pkg) target = some (define u.sig (procedure u)) ∧
      u ∈ pkg.units ∧ u.sig.head.key = target := by
  have single : pkg.units.filter (fun u => decide (u.sig.head.key = target)) = [u] := by
    unfold choose at hit
    split at hit <;> first | contradiction | cases hit; assumption
  have contains := List.mem_filter.mp (show u ∈ pkg.units.filter
      (fun u => decide (u.sig.head.key = target)) by rw [single]; simp)
  refine ⟨Linking.unique.mpr ?_,contains.1,of_decide_eq_true contains.2⟩
  simp only [candidates,modules,List.flatten_cons,List.flatten_nil,List.append_nil,List.filter_map]
  change List.map _ (pkg.units.filter fun u => decide (u.sig.head.key = target)) = _
  rw [single]
  rfl

end Production.Standard.General.History.SourcePlace.Calls.Replay
