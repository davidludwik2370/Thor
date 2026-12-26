import ThorShipInput
import ThorShipPublish

namespace ThorShipCall
open ThorShipPlan
open ThorShipReads (run)
open ThorShipInput (Request Job)

theorem installed : (include_str "../rust/src/delivery_plan.rs") = ThorShipPlan.rust := by
  decide +kernel

-- Explicit flags are the effective native flags after adaptation. Keep
-- the argument vector intact, including spaces, non-ASCII and equals signs.
structure Options where
  program : String
  target : String
  file : Bool
  flags : List String
  environment : List (String × String)
  output : String
  raw : Bool
  deriving DecidableEq, Repr

def testing (r : Request) := r.action == .test || r.flags.contains "-build-mode:test"
def header (o : Options) := [o.target] ++ (if o.file then ["-file"] else []) ++ o.flags
def extra (r : Request) (o : Options) :=
  (if o.raw then [] else ["-json-errors"]) ++
  (if wants (name r.action) (testing r) && !o.flags.any (·.startsWith "-out:")
    then ["-out:" ++ o.output] else []) ++
  (if r.action == .test then ["-build-mode:test"] else []) ++
  (if o.raw || r.flags.any (·.startsWith "-max-error-count:") then [] else ["-max-error-count:10000"])

abbrev Call := String × List String × List (String × String)
def call (r : Request) (o : Options) : Option Call :=
  if r.action = .transpile then none else
    some (o.program, verb (name r.action) (testing r) :: (header o ++ extra r o), o.environment)

theorem routed (r o) : call r o =
    (native (testing r) r.action).map (fun v => (o.program,v :: (header o ++ extra r o),o.environment)) := by
  rw [← action]; unfold call; split <;> rfl

theorem handoff {r o c} (ok : call r o = some c) :
    ∃ v, native (testing r) r.action = some v ∧ c.1 = o.program ∧ c.2.2 = o.environment ∧
      c.2.1 = v :: o.target :: ((if o.file then ["-file"] else []) ++ (o.flags ++ extra r o)) := by
  rw [routed,Option.map_eq_some_iff] at ok
  obtain ⟨v,h,rfl⟩ := ok
  exact ⟨v,h,rfl,rfl,by simp [header]⟩

theorem noBackend (r o) : call r o = none ↔ r.action = .transpile := by
  simp [call]

theorem outputPolicy (r : Request) (o : Options) :
    (wants (name r.action) (testing r) && !o.flags.any (·.startsWith "-out:")) = true ↔
    native (testing r) r.action = some "build" ∧ r.action ≠ .publish ∧
      ∀ flag ∈ o.flags, flag.startsWith "-out:" = false := by
  simp [autoOutput,and_assoc]

-- The single-module retry copies the program, target and environment.
def retry (c : Call) : Call :=
  (c.1,(c.2.1.filter (· != "-use-separate-modules")) ++ ["-use-single-module"],c.2.2)

theorem preserves (c) : (retry c).1 = c.1 ∧ (retry c).2.2 = c.2.2 ∧
    ((retry c).2.1.filter (· != "-use-single-module")) =
      c.2.1.filter (fun s => s != "-use-separate-modules" && s != "-use-single-module") := by
  simp [retry,List.filter_filter,Bool.and_comm]

-- Capture the executable's identity and all inherited inputs selected
-- by the caller. Explicit assignments override inherited names.
def effective (overrides : List (String × String)) (name : String) : Job (Option String) :=
  match overrides.lookup name with
  | some value => .done (some value)
  | none => .ask (.environment name) fun
    | .missing => .done none
    | .resolved s => .done (some s)
    | _ => .fail

def observe (c : Call) (keys : List String) : Job (ThorInput.Bytes × List (Option String)) :=
  .ask (.tool c.1) fun
    | .data b => ThorShipReads.bind (ThorShipInput.collect (effective c.2.2) keys)
        fun env => .done (b,env)
    | _ => .fail

theorem tool {c keys w b env} (ok : run w (observe c keys) = some (b,env)) :
    w (.tool c.1) = some (.data b) ∧
    keys.mapM (fun k => run w (effective c.2.2 k)) = some env := by
  simp [observe,run,Option.bind_eq_some_iff] at ok
  obtain ⟨v,hv,h⟩ := ok
  cases v with
  | data bytes =>
    simp [ThorShipReads.chain,ThorShipInput.gather,run,Option.bind_eq_some_iff] at h
    grind
  | _ => contradiction

end ThorShipCall
