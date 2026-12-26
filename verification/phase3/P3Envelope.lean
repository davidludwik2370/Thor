import P3MirrorRoute
import P3InspectionRoute
import P3NativeFlags

/- Derive the delivered header from the original selected request.
   The lowerer chooses where it emitted code. It does not choose the
   caller directory, command, tool, user flags or collection settings. -/
namespace Production.Publication.Mirror.Envelope
open PartC Scaffold
set_option autoImplicit false

structure Output where
  entry : Native.Entry
  pieces : List Piece
  hostTrace : List Effect
  generated : Tree
  sources : Project
  destinations : List (String × String)
  inventory : List (String × Forest)

def read (p : Platform) : List String → Option Options
  | [] => none
  | cwd :: argv => do
    let c ← Argv.parse argv
    let custom := c.collections.reverse.map fun pair =>
      (pair.1,Origins.absolute (p.host.1 == "windows") cwd pair.2)
    let lib := (Origins.builtin p c "thor").toList.map ("thor",·)
    return ⟨cwd, Origins.tool p c, ThorShipPlan.name c.action,
      c.flagsForSelection,custom ++ lib⟩

theorem selected {p x src}
    (prepared : ThorShipReads.run (Physical.effective x)
      (Origins.prepare p (Origins.request x)) = some src) :
    read p (Load.invocation x) = some (src.settings p) := by
  have ok := Origins.prepared prepared
  have argv : Argv.parse x.argv = some src.command := ok.1
  have cwd : x.cwd = src.cwd := ok.2.1
  simp only [Load.invocation,read,argv,cwd,bind,Option.bind_some]
  rfl

def Output.draft (o : Output) (settings : Options) : Draft :=
  ⟨o.pieces,o.entry.prefix ++ settings.encode,o.hostTrace,o.generated,
    o.sources,o.destinations,o.inventory⟩

def finish (input : Option Options) : Answer Output → Answer Draft
  | .done o => match input with
    | some config => .done (o.draft config)
    | none => .failed "missing or malformed invocation in selected snapshot"
  | .failed why => .failed why
  | .refused ds => .refused ds
  | .diverged => .diverged

abbrev Producer := Machine Typed Output Rewrite

def attach (m : Producer) : Planner where
  State := Option Options × m.State
  enter a x := (read a.platform x.snapshot.flags,m.enter a x)
  kind q := m.kind q.2
  step a q := match m.step a q.2 with
    | .next k => .next (q.1,k)
    | .halt y => .halt (finish q.1 y)

theorem forward {m : Producer} {a q y} (opts : Option Options) (ran : Runs m a q y) :
    Runs (attach m) a (opts,q) (finish opts y) := by
  induction ran with
  | halt stop => exact .halt (by simp [attach,stop])
  | next step _ ih => exact .next (by simp [attach,step]) ih

theorem reflected {m : Producer} {a q y} (ran : Runs (attach m) a q y) :
    ∃ z, Runs m a q.2 z ∧ finish q.1 z = y := by
  induction ran with
  | halt stop =>
    simp only [attach] at stop
    split at stop <;> cases stop
    exact ⟨_,.halt (by assumption),rfl⟩
  | next step _ ih =>
    simp only [attach] at step
    split at step <;> cases step
    obtain ⟨z,h,yes⟩ := ih
    exact ⟨_,.next (by assumption) h,yes⟩

theorem sameOutcome (m : Producer) (a : Attempt) (x : Typed) :
    execute (attach m) a x = finish (read a.platform x.snapshot.flags) (execute m a x) := by
  by_cases halts : ∃ y, Runs m a (m.enter a x) y
  · obtain ⟨y,ran⟩ := halts
    rw [reached ran]
    exact reached (forward _ ran)
  · have no : ¬ ∃ y, Runs (attach m) a ((attach m).enter a x) y := by
      rintro ⟨_,h⟩
      obtain ⟨_,ran,_⟩ := reflected h
      exact halts ⟨_,ran⟩
    unfold execute
    rw [dite_eq_right no,dite_eq_right halts]
    rfl

theorem bindOutput {m a x draft}
    (done : execute (attach m) a x = .done draft) :
    ∃ out opts, execute m a x = .done out ∧ read a.platform x.snapshot.flags = some opts ∧
      draft = out.draft opts := by
  rw [sameOutcome] at done
  cases h : execute m a x <;> rw [h] at done <;> try contradiction
  cases opts : read a.platform x.snapshot.flags <;> rw [opts] at done <;> try contradiction
  exact ⟨_,_,rfl,rfl,(Answer.done.inj done).symm⟩

end Production.Publication.Mirror.Envelope
