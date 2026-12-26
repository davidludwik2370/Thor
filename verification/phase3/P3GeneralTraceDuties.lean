import P3GeneralTracePrefixes

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime Agreement.Activation General.Reference
set_option autoImplicit false

structure Report where
  receipt : Receipt
  frames : List Sample

-- Keep these results distinct. A normal endpoint does not imply that
-- every retained slice was charged, or that every call was projected.
def review (pkg : Package) (fuel : Nat) : Option Report := do
  let p := project pkg
  let q := beginAt pkg
  guard (linear p fuel q)
  let (zs,a) ← walk p fuel q
  guard (a.result = .returned [])
  let log := zs.map (event p)
  let [] ← ledger q.1 [] log | none
  return ⟨⟨log,a⟩,← samples pkg zs⟩

variable {pkg fuel report}

theorem reviewed (done : review pkg fuel = some report) :
    history pkg fuel = some report.receipt ∧
    Safety.Proper (labels (project pkg)) (Flow.Entry (project pkg).machine) ∧
    ∃ zs, walk (project pkg) fuel (beginAt pkg) = some (zs,report.receipt.answer) ∧
      (calls pkg zs).map (measure pkg zs) = report.frames.map some := by
  obtain ⟨_,det,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨zs,a⟩,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨final,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases final with
  | cons => contradiction
  | nil =>
    obtain ⟨frames,captured,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    have h : history pkg fuel = some ⟨zs.map (event (project pkg)),a⟩ := by
      simp [history,found,ok,paid]
    exact ⟨h,proper h (by simpa [guard,failure] using det),zs,found,allCalls captured⟩

theorem observedCall (done : review pkg fuel = some report) {sample}
    (inside : sample ∈ report.frames) :
    sample.unit ∈ pkg.units ∧ sample.unit.sig.head.key = sample.site.declaration ∧
    ∃ q t last xs ys, Measured (project pkg) (modules pkg) sample.unit.sig (procedure sample.unit)
      sample.site q t last xs ys ∧
      sample.frame = observe (view (project pkg) sample.unit.sig sample.site)
        sample.site.id q t xs ys ∧
      ∃ i, xs ++ ys = (report.receipt.events.drop i).map Prod.fst := by
  obtain ⟨whole,_,zs,trace,all⟩ := reviewed done
  have mem : some sample ∈ (calls pkg zs).map (measure pkg zs) := by
    rw [all]
    exact List.mem_map_of_mem inside
  obtain ⟨i,_,hit⟩ := List.mem_map.mp mem
  obtain ⟨member,key,q,t,last,xs,ys,frame,same,position⟩ := measured whole trace hit
  exact ⟨member,key,q,t,last,xs,ys,frame,same,i,position⟩

def check (api : Public) (required : Context → Observation → Prop)
    (host : Platform) (req : Production.Origins.Prepared) (fuel : Nat) : Option Report := do
  let pkg ← fromSource host req
  let report ← review pkg fuel
  let plain ← Surface.confirm api required host req fuel
  guard (plain = report.receipt.answer)
  return report

-- Keep the ordinary language definition. Agreement on a tested call
-- does not grant a missing source rule or a safety verdict.
theorem checked {api required host req}
    (ok : check api required host req fuel = some report) :
    (∃ pkg, fromSource host req = some pkg ∧ review pkg fuel = some report) ∧
      Surface.confirm api required host req fuel = some report.receipt.answer := by
  obtain ⟨pkg,front,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,found,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,plain,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have eq : a = report.receipt.answer := by simpa [guard,failure] using same
  exact ⟨⟨pkg,front,found⟩,eq ▸ plain⟩

end Production.Standard.General.History.SourcePlace.Calls.Replay
