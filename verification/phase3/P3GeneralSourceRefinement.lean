import P3GeneralSourceArgumentFocus

namespace Production.Standard.General.Source.Raw.Initial
open Sequence.Fold
open Compile (Script Saved)
set_option autoImplicit false

-- Re-establish every provisional lookup on the complete project before
-- handing the typed constants to checking and runtime assembly.
def consistent (s : Universe) (history : List Evidence) : Bool :=
  match Question.solve s with
  | none => false
  | some ds => history.all (stable s (Question.answers ds))

theorem finalScope {s history} (ok : consistent s history) :
    ∃ ds, Question.solve s = some ds ∧ ∀ e ∈ history,
      Catalog.active (Question.answers ds) e.path = some true ∧
      (∀ kb ∈ e.decisions, Question.answers ds kb.1 = some kb.2) ∧
      ∀ r ∈ e.reads, lookup s (Question.answers ds) r.query = some r.expected := by
  unfold consistent at ok
  split at ok
  · contradiction
  · exact ⟨_,by assumption,fun e used => preserved (List.all_eq_true.mp ok e used)⟩

-- Runtime switch results can be arguments of an executed helper,
-- never a source of constant declarations just because the guard folds.
def runtimeChoice : Operand → Bool
  | .dispatch .. | .choice .. | .unwrap .. => true
  | .series _ _ xs | .compute _ _ xs | .call _ xs => xs.any runtimeChoice
  | .directive _ _ x => runtimeChoice x
  | _ => false

-- A static result can be ready even when skipped applications have
-- no receipts. Check both arms against the selected type. Read the
-- result with the same lazy primitive used to decide job guards.
def residual (s : Universe) (ds : Question.Decisions) (cmd : Argv.Command) (r : Root) :
    Option (Evidence × PartC.Site × PartC.Value) := do
  guard r.required
  let a := Question.answers ds
  guard (Catalog.active a r.path == some true)
  let key := site r.unit r.term
  guard ((s.computed.lookup key).isNone && (closedScalar s a a r.unit r.term).isNone)
  let x ← operand s a r
  guard (!runtimeChoice x && (Compile.mode cmd == .override || !Compile.barrier x))
  let ty ← x.known
  let _ ← graph s a cmd x.targets
  let code ← Operand.plan (files := s.files.map Prod.fst) (cmd := cmd) [(key,[])] x (key,[(ty,.value)])
  guard code.transfers.isEmpty
  let result ← Compile.read [] x ty
  let [v] := Resolved.Core.Early.encode [result] | none
  guard (ty = .native v.ty ∧ (Constant.restore v).isSome)
  let reads ← closure s a (← snapshot s a r.unit r.term)
  return (⟨r.path,reads,ds⟩,key,v)

def refine (cmd : Argv.Command) (rs : List Root) (finish : Universe → Saved → Script) :
    Nat → Universe → List Evidence → Saved → Script
  | left,s,history,saved =>
    match questions s with
    | none => .gap
    | some qs =>
      let ds := Question.infer s qs
      let a := Question.answers ds
      let v := view s a
      if !history.all (stable v a) then .gap else
      match rs.findSome? (prepare v ds cmd) with
      | none =>
        match rs.findSome? (residual v ds cmd) with
        | none => if consistent s history then finish s saved else .gap
        | some (e,k,v) =>
          match left with
          | 0 => .gap
          | n+1 => refine cmd rs finish n {s with computed := (k,⟨v,[]⟩)::s.computed} (e::history) saved
      | some p =>
        match left with
        | 0 => .gap
        | n+1 => issue p s saved (fun next => refine cmd rs finish n next (p.evidence :: history))

def runtime (i : Origins.Prepared) (s : Universe) (saved : Saved) : Script :=
  if saved.isEmpty then Compile.script i s else
  match Compile.batch i s with
  | some (k,ms,abi,js) =>
    Compile.resume (Check.allRows ms) (Compile.finishWith ms k abi) js saved
  | none => match Process.interpret i s with
    | some (.invalid c cs) => .finish (.invalid c cs)
    | _ => Compile.stored i s saved

-- Each continuation consumes a fresh (instance, application) and
-- only adds checked argument images. All other syntax is re-read by
-- the ordinary body rules. A missing continuation is an open reading.
-- The depth here only bounds search for a finite derivation.
def complete (i : Origins.Prepared) : Nat → Universe → Saved → Script
  | left,s,saved =>
    match runtime i s saved with
    | .gap =>
      match left with
      | 0 => .gap
      | n+1 =>
        match Compile.Arguments.find s (Requests.project i.command) with
        | some (c,w) => Compile.Arguments.advance c w saved (complete i n)
        | none => .gap
    | done => done

theorem unchanged {i s saved} (done : runtime i s saved ≠ .gap) (n) :
    complete i n s saved = runtime i s saved := by
  rw [complete.eq_def]
  cases h : runtime i s saved <;> simp_all

def applications (s : Universe) :=
  s.userFiles.foldl (fun n page => n + fold (α := Nat) (fun t xs =>
    (if (header t).kind == "Call" then 1 else 0) + (xs.map Prod.snd).sum) page.2) 0

-- The quick reader uses one round per syntactic call. Different
-- specializations of the same body may require more rounds. The
-- source judgment allows any finite derivation (ArgumentDepth).
def start (i : Origins.Prepared) (s : Universe) (extra := 0) : Script :=
  if !s.computed.isEmpty || !s.stagedArgs.isEmpty then .gap else
  -- Import and declaration syntax failures precede all host jobs.
  if Check.beforeJobs s then Compile.script i s else
  match roots s with
  | none => .gap
  | some rs =>
    let points := (rs.flatMap sites).eraseDups
    let finish := complete i (applications s + extra)
    if points.isEmpty then finish s [] else
    refine (Requests.project i.command) rs finish (points.length + rs.length) s [] []

theorem rejectedOpening {s p} (fresh : s.computed = []) (clean : s.stagedArgs = []) (atSite : Openings.fault s = some p)
    (i : Origins.Prepared) :
    start i s = .finish (.invalid ⟨"check","names-import",p,[]⟩ []) := by
  simp [start,fresh,clean,Check.beforeJobs,Check.early,atSite]
  exact Compile.retains (Process.refused.mpr (Check.failedOpening atSite i))

theorem empty {i s} (dirty : s.computed ≠ []) :
    start i s = .gap := by simp [start,dirty]

theorem noWork {i s rs} (fresh : s.computed = []) (clean : s.stagedArgs = [])
    (terms : roots s = some rs) (plain : (rs.flatMap sites).eraseDups = [])
    (done : Compile.script i s ≠ .gap) :
    start i s = Compile.script i s := by
  have settled : runtime i s [] ≠ .gap := by simpa [runtime] using done
  simp [start,fresh,clean,terms,plain,unchanged settled,runtime]

end Production.Standard.General.Source.Raw.Initial
