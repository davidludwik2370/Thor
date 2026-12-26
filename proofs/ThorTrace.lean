/- Instrumentation selection on retained ordinary procedures. The selected
   frontend supplies the attribute keys separately from payload text. This
   concerns compiler-added hooks, not the behavior of the debugging library. -/
namespace ThorTrace
inductive Mode where
  | off | basic | trace
  deriving DecidableEq
inductive Hook where
  | basic | trace | entry
  deriving DecidableEq

structure Options where
  mode : Mode
  address : Bool

abbrev Attributes := List (String × String)

def tracking : Mode → List Hook
  | .off => []
  | .basic => [.basic]
  | .trace => [.trace]

def plan (options : Options) (retained entry : Bool) (attrs : Attributes) :=
  if !retained || attrs.any (fun a => a.1 == "naked") then []
  else (if entry then tracking options.mode else []) ++
    (if options.address && !attrs.any (fun a => a.1 == "no_sanitize_address") then [.entry] else [])

theorem keys (o r e) (xs ys : Attributes) (same : xs.map Prod.fst = ys.map Prod.fst) :
    plan o r e xs = plan o r e ys := by
  have eq (k : String) := congrArg (fun l : List String => l.any (· == k)) same
  simp only [List.any_map,Function.comp_def] at eq
  simp only [plan,eq]

theorem off (r e xs) : plan ⟨.off,false⟩ r e xs = [] := by
  simp [plan,tracking]

theorem once (o : Options) (e) (xs : Attributes)
    (ok : "naked" ∉ xs.map Prod.fst) :
    (plan o true e xs).filter (· != .entry) = if e then tracking o.mode else [] := by
  have h : xs.any (fun a => a.1 == "naked") = false := by
    simp [List.any_eq_false]
    intro a b mem eq
    exact ok (List.mem_map.mpr ⟨(a,b),mem,eq⟩)
  unfold plan
  rw [h]
  obtain ⟨mode,address⟩ := o
  cases e <;> cases mode <;> simp [tracking] <;> split <;> decide

end ThorTrace
