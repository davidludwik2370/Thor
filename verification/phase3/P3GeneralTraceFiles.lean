import P3GeneralTraceHandoff
import P3GeneralSurface

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Resolved General.Reference
set_option autoImplicit false

structure UnitDef where
  sig : Profile
  term : TermTree
  summary : Option Contracts.Summary

def procedure (u : UnitDef) : Procedure :=
  fun _ env n => .handle (eval operations env u.term) (deliver u.sig n env u.summary)

def linkOne (env : Contracts.Table) (pair : Core.Decl × Nat) : Option UnitDef := do
  let f ← env.lookup (toString pair.2)
  let d ← profile pair.1 f.func.head
  return ⟨d,← liftTree pair.1.body,f.contract⟩

structure Package where
  units : List UnitDef
  root : Callee

def fromSource (host : Platform) (req : Production.Origins.Prepared) : Option Package := do
  let (files,root) ← Surface.elaborate host req
  guard (Core.formed files root)
  let hs ← Surface.callingConvention host.host (← Surface.table host req)
  let env ← Surface.Ownership.link hs files
  guard (env.all (Surface.Ownership.verifies env ·.2))
  let units ← files.flatten.zipIdx.mapM (linkOne env)
  return ⟨units,root⟩

def modules (pkg : Package) : Linking.Modules Datum Ground :=
  [pkg.units.map fun u => define u.sig (procedure u)]

def project (pkg : Package) : Project Datum where
  pointerBytes := 8
  positive := by decide
  table := Linking.table (modules pkg)
  entry
    | .start .. => some (.bind (.call pkg.root pkg.root.1 []) fun out =>
        if out.isEmpty then skip else malformed "main returned values")
    | .invoke .. => none
  encode _ := []

def beginAt (pkg : Package) :=
  config (project pkg) (Authority.enter Literal.initial [])
    (.bind (.call pkg.root pkg.root.1 []) fun out =>
      if out.isEmpty then skip else malformed "main returned values") [] 0

theorem reached (pkg : Package) :
    Flow.Entry (project pkg).machine (beginAt pkg) :=
  ⟨[],[],Flow.emptyInput,rfl⟩

theorem selected {host req pkg} (obtained : fromSource host req = some pkg) :
    ∃ files hs env raw,
      Surface.elaborate host req = some (files,pkg.root) ∧ Core.formed files pkg.root ∧
      Surface.table host req = some raw ∧ Surface.callingConvention host.host raw = some hs ∧
      Surface.Ownership.link hs files = some env ∧
      (∀ f ∈ env, Contracts.verify env f.2 = .ok ()) ∧
      files.flatten.zipIdx.mapM (linkOne env) = some pkg.units := by
  obtain ⟨⟨files,root⟩,front,rest⟩ := Option.bind_eq_some_iff.mp obtained
  obtain ⟨_,typed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨raw,headers,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨hs,conv,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨env,linked,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,all,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨us,lifted,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  refine ⟨files,hs,env,raw,front,by simpa [guard,failure] using typed,
    headers,conv,linked,?_,lifted⟩
  intro f mem
  have passed : env.all (Surface.Ownership.verifies env ·.2) := by
    simpa [guard,failure] using all
  have yes := List.all_eq_true.mp passed f mem
  unfold Surface.Ownership.verifies at yes
  cases test : Contracts.verify env f.2 with
  | ok a => cases a; rfl
  | error _ => rw [test] at yes; contradiction

end Production.Standard.General.History.SourcePlace.Calls.Replay
