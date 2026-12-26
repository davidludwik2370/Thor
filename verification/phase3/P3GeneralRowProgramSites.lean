import P3GeneralRowAtTransfer

/- Expose the caller syntax of the selected source file alongside its
   executable scripts. The selection is the very same one used by the
   command rule, including precedence of ordinary package resolution. -/
namespace Production.Standard.General.History.Origins.Storage.Source
open Contracts.Rows Contracts.Rows.Caller
set_option autoImplicit false

structure Program where
  helpers : Helpers
  body : List Stmt
  plans : Scripts

def file (f : Packages.Page) : Option Program := do
  let (hs,body) ← bindFile f
  let [] ← Caller.inspect hs | none
  let .ok plans := Caller.paths f.weight body | none
  return ⟨hs,body,plans⟩

theorem parsed {f program} (ok : file f = some program) :
    bindFile f = some (program.helpers,program.body) ∧
    Caller.paths f.weight program.body = .ok program.plans ∧
    decideFile f = some (.accepted program.helpers program.plans) := by
  unfold file at ok
  obtain ⟨⟨hs,stmts⟩,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨issues,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases issues with
  | cons => contradiction
  | nil =>
    cases hit : Caller.paths f.weight stmts with
    | error => simp [hit] at ok
    | ok scripts =>
      simp [hit] at ok
      subst program
      exact ⟨found,hit,by simp [decideFile,found,checked,hit]⟩

def select (w : ThorShipReads.World) (p : PartC.Platform) (i : Production.Origins.Prepared)
    (n : Nat) : Option Program := do
  guard (Packages.admits p i)
  let e ← i.entries.head?
  let c := Packages.context p i
  let q := Discovery.after w (Packages.requests c) i.root n
  guard (q.pending.isEmpty &&
    (Packages.linked c e.dir q (ThorShipReads.run w (Packages.bindings q.visited))).isNone)
  let [src] := q.sources | none
  let f ← Packages.page c src
  guard (f.dir == e.dir)
  file f

theorem selected {w p i n program} (ok : select w p i n = some program) :
    Packages.rowDecision w p i n = some (.accepted program.helpers program.plans) ∧
    ∃ f, bindFile f = some (program.helpers,program.body) ∧
      Caller.paths f.weight program.body = .ok program.plans ∧
      ∀ entry ∈ program.helpers, Contracts.Rows.audit entry.2 = some [] := by
  unfold select at ok
  obtain ⟨_,admit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e,entry,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ready,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i src one
  obtain ⟨f,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,dir,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨body,plans,verdict⟩ := parsed ok
  refine ⟨?_,f,body,plans,clean verdict⟩
  simp [guard,failure] at admit ready dir
  simp [Packages.rowDecision,derive,entry,one,found,verdict,admit,ready,dir,guard]

end Production.Standard.General.History.Origins.Storage.Source
