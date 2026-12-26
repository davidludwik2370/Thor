import P3Driver
import P3Rank

namespace Production.Load.Bound
open PartC Physical
open ThorShipReads (World run capture)
open ThorFrontDiscovery (Image Entry)
set_option autoImplicit false
set_option maxHeartbeats 1700000

-- Every file in the physical read history, including one with no
-- imports or an inactive tag, was actually visited by the scanner.
private theorem decodedBatch {f : Physical.Imports} {es out}
    (good : List.mapM f es = some out) :
    ∀ e ∈ es, ∃ ds, f e = some ds := by
  induction es generalizing out with
  | nil => simp
  | cons a as ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at good
    obtain ⟨x,h,xs,t,_⟩ := good
    intro e mem
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨x,h⟩
    · exact ih t e inside

theorem scanned {w lib img root q}
    (walk : Walked w (Imports.queue lib img) root q) :
    ∀ e ∈ q.sources, ∃ selected, Frontend.select img e = some selected := by
  induction walk with
  | start => simp [initial]
  | @more prev next _ pending moved ih =>
    cases eq : prev.pending with
    | nil => contradiction
    | cons req tail =>
      by_cases seen : req ∈ prev.visited
      · simp [advance,eq,seen,run] at moved
        cases moved
        exact ih
      simp only [advance,eq,seen,↓reduceIte,ThorShipReads.chain,Option.bind_eq_some_iff] at moved
      obtain ⟨es,_,hit⟩ := moved
      split at hit
      · contradiction
      · rename_i ds mapped
        simp only [run,Option.some.injEq] at hit
        subst next
        intro e mem
        rcases List.mem_append.mp mem with old|new
        · exact ih e old
        obtain ⟨_,read⟩ := decodedBatch mapped e new
        cases onDisk : Frontend.select img e with
        | none => simp [Imports.queue,Imports.imports,onDisk] at read
        | some v => exact ⟨v,rfl⟩

def policies (command : Argv.Command) (img : Image) (es : List Entry) :=
  es.filterMap fun e => (Frontend.select img e).join.map fun u =>
    (Origins.key e.dir e.name, native (command.has "--odin-compatible") u)

theorem covered {img : Image} {es : List Entry}
    (success : ∀ e ∈ es, ∃ selected, Frontend.select img e = some selected)
    (cmd : Argv.Command) : table cmd img es = some (policies cmd img es) := by
  unfold table policies
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨selected,first⟩ := success e List.mem_cons_self
    specialize ih (fun f h => success f (List.mem_cons_of_mem _ h))
    obtain ⟨rest,ok,eq⟩ := Option.map_eq_some_iff.mp ih
    cases selected <;> simp [List.mapM_cons,policy,first,ok,List.reduceOption] at eq ⊢ <;> exact eq

theorem inTable {cmd img es entry} :
    entry ∈ policies cmd img es ↔
      ∃ e ∈ es, ∃ u, Frontend.select img e = some (some u) ∧
        (Origins.key e.dir e.name,native (cmd.has "--odin-compatible") u) = entry := by
  simp only [policies,List.mem_filterMap,Option.map_eq_some_iff]
  simp [Option.join_eq_some_iff]

-- Recompute at the actual configuration. No independent choice of
-- bounds, log or auxiliary resources is necessary on this pass.
theorem prepared {fail p x q} (ok : Ready (driver fail) p x q) :
    ∃ cmd, Argv.parse x.argv = some cmd ∧
      readSettings (driver fail) q = some
        (⟨policies cmd q.session.config q.walk.sources,[]⟩,[]) := by
  obtain ⟨start,walk,_⟩ := ok
  obtain ⟨prepared,ran,_⟩ := sameEntry start
  have args : Argv.parse x.argv = some prepared.command := (Origins.prepared ran).1
  have found := covered (scanned walk) prepared.command
  have cfg : Imports.setup q.session.job = some q.session.config := by
    simp only [readOptions,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at start
    obtain ⟨⟨_,_⟩,_,_,_,_,result,eq⟩ := start
    rw [← eq]
    exact result
  refine ⟨prepared.command,args,?_⟩
  simp [readSettings,driver,settings,(configured start).1,args,cfg,found,capture]

theorem recorded {fail a x s} (done : execute (loader (driver fail)) a x = .done s) :
    ∃ cmd, Argv.parse x.argv = some cmd ∧
      s.boundsPerFile = policies cmd s.image s.image.disk ∧ s.resources = [] := by
  obtain ⟨q,aux,log,ready,_,actual,rfl⟩ := (collected done).1
  obtain ⟨cmd,parsed,found⟩ := prepared ready
  rw [found] at actual
  cases actual
  exact ⟨cmd,parsed,rfl,rfl⟩

theorem noToolchainHalt (fail : Early) (scope src dst) :
    TerminalSound (loader (driver fail)) scope src dst .toolchain := by
  intro a x s y _ path branch halt
  have h : authentic (driver fail) a.platform x s := by
    clear halt branch
    induction path with
    | initial => rfl
    | advance _ moved ih => exact transition ih moved
  change State at s
  cases s with
  | resources q =>
    obtain ⟨cmd,parsed,record⟩ := prepared h.1
    unfold readSettings at record
    change Load.step (driver fail) a (.resources q) = .halt y at halt
    simp [step,record] at halt
  | _ => contradiction

end Production.Load.Bound
