import P3GeneralTraceSignature

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Agreement Agreement.Activation
set_option autoImplicit false

structure Sample where
  site : Stack.SiteOf
  unit : UnitDef
  frame : Agreement.Frame

def measure (pkg : Package) (zs : List (Point (project pkg))) (i : Nat) :
    Option Sample := do
  let (q,e)::tail := zs.drop i | none
  let x ← identify (p := project pkg) q
  let u ← choose pkg x.declaration
  let (xs,t,ys) ← splitExit (p := project pkg) x.outer ((q,e)::tail)
  guard (verify u.sig (Stack.args (α := Datum) q.2.current)
    ((Stack.exiting (α := Datum) x.outer t.2).getD []))
  return ⟨x,u,observe (view (project pkg) u.sig x) x.id q t xs ys⟩

def calls (pkg : Package) (zs : List (Point (project pkg))) :=
  (List.range zs.length).filter fun i =>
    (zs[i]?.bind (fun point => identify (p := project pkg) point.1)).isSome

def samples (pkg : Package) (zs : List (Point (project pkg))) :=
  (calls pkg zs).mapM (measure pkg zs)

variable {pkg : Package} {zs : List (Point (project pkg))} {fuel receipt i sample}

theorem measured (whole : history pkg fuel = some receipt)
    (trace : walk (project pkg) fuel (beginAt pkg) = some (zs,receipt.answer))
    (hit : measure pkg zs i = some sample) :
    sample.unit ∈ pkg.units ∧ sample.unit.sig.head.key = sample.site.declaration ∧
    ∃ q t last xs ys,
      Measured (project pkg) (modules pkg) sample.unit.sig (procedure sample.unit)
        sample.site q t last xs ys ∧
      sample.frame = observe (view (project pkg) sample.unit.sig sample.site)
        sample.site.id q t xs ys ∧ xs ++ ys = (receipt.events.drop i).map Prod.fst := by
  unfold measure at hit
  cases atCall : zs.drop i with
  | nil => rw [atCall] at hit; contradiction
  | cons pair tail =>
    obtain ⟨q,e⟩ := pair
    rw [atCall] at hit
    obtain ⟨x,begin,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,found,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨xs,t,ys⟩,cut,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,valid,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨lookup,inside,selected⟩ := chosen found
    obtain ⟨last,ran,joined⟩ := activation (d := u.sig) whole trace atCall begin cut
    exact ⟨inside,selected,q,t,last,xs,ys,⟨rfl,lookup,ran,
      fitted (by simpa [guard,failure] using valid)⟩,rfl,joined⟩

-- Reject the whole projection if even one visit does not have a
-- complete frame. This includes calls outside annotated procedures.
theorem allCalls {frames} (ok : samples pkg zs = some frames) :
    (calls pkg zs).map (measure pkg zs) = frames.map some := by
  unfold samples at ok
  generalize calls pkg zs = is at *
  induction is generalizing frames with
  | nil => cases ok; rfl
  | cons j js ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨f,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fs,tail,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    simp only [List.map_cons,first,ih tail]

end Production.Standard.General.History.SourcePlace.Calls.Replay
