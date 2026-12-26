import ThorFrontHistory

/- Produce the only admissible report from an input and a traversal budget.
   A matching native run is necessary and sufficient for acceptance. No
   native evidence is read by derive, including ordering and binding targets. -/
namespace ThorFrontCanonical
open ThorFrontDiscovery ThorFrontCatalog ThorFrontFiles ThorFrontApply ThorFrontBodies
open ThorFrontExpr ThorFrontCompose ThorFrontProject ThorFrontUnified

def rowOf (p : Project) (as : Answers) (d : Key × Trace) : Row :=
  let (k,t) := d
  ⟨k.proc,renderEnv k.env,t.uses.map (projectUse k),t.facts,
   (bodyLinks p as k.proc).getD [],t.via.map Indirect.observed⟩

def canonical (w : World) (ns : Nodes) (p : Project) : Run :=
  let data := expected w.catalog p
  let r : Report := ⟨ThorFrontGraph.filesOf w.catalog.hs,ns.map (rowOf p data.trace)⟩
  ⟨r,r,data⟩

def coherent (w : World) (ns : Nodes) (p : Project) :=
  let r := canonical w ns p
  !ns.isEmpty && compareRows ns r.first.rows && r.first.rows.all (matchesRow p r.data.trace)

def derive (img : Image) (root : String) (flags : Flags) (fuel : Nat) : Option Run := do
  let (w,ns) ← ThorFrontClosure.compute img root flags fuel
  let p ← collect w.catalog
  guard (coherent w ns p)
  return canonical w ns p

theorem generated {ns : Nodes} {xs : List Row} {p as}
    (cmp : compareRows ns xs = true) (links : ∀ r ∈ xs, bodyLinks p as r.proc = some r.links) :
    xs = ns.map (rowOf p as) := by
  induction ns generalizing xs with
  | nil => cases xs <;> simp_all [compareRows]
  | cons head ns ih =>
    obtain ⟨k,t⟩ := head
    cases xs with
    | nil => contradiction
    | cons r xs =>
      simp only [compareRows,Bool.and_eq_true] at cmp
      have good := cmp.1
      simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at good
      have fields := good.1
      obtain ⟨proc,subst,calls,facts,via⟩ := fields
      have obs := links r List.mem_cons_self
      rw [proc] at obs
      have eq : r = rowOf p as (k,t) := by
        cases r
        simp only [rowOf,obs,Option.getD_some,Row.mk.injEq]
        exact ⟨proc,subst,calls,facts,trivial,via⟩
      rw [List.map_cons,ih cmp.2 (fun r m => links r (List.mem_cons_of_mem _ m)),eq]

theorem fixed {img root flags a b w ns p}
    (ok : verify img root flags a b = some (w,ns,p)) :
    a = canonical w ns p ∧ b = canonical w ns p ∧ coherent w ns p = true := by
  obtain ⟨chk,_,left,right,all⟩ := components ok
  obtain ⟨_,_,_,_,_,listing⟩ := image ok
  have single : ∀ r ∈ reports a b, r = (canonical w ns p).first := by
    intro r mem
    obtain ⟨path,cmp,links⟩ := all r mem
    have eq := generated cmp links
    cases r
    simp only [canonical,expected,Report.mk.injEq]
    exact ⟨path.trans listing,eq⟩
  have x := single a.first (by simp [reports])
  have y := single a.again (by simp [reports])
  have z := single b.first (by simp [reports])
  have t := single b.again (by simp [reports])
  refine ⟨by cases a; exact (Run.mk.injEq _ _ _ _ _ _).mpr ⟨x,y,left⟩,
    by cases b; exact (Run.mk.injEq _ _ _ _ _ _).mpr ⟨z,t,right⟩,?_⟩
  obtain ⟨_,cmp,links⟩ := all a.first (by simp [reports])
  have nonempty : ns.isEmpty = false := by
    simp [check,guard,Option.bind_eq_some_iff] at chk
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨h,_⟩,rfl,rfl⟩ := chk
    simpa using h
  rw [x] at cmp links
  simp only [coherent,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,matchesRow,
    decide_eq_true_eq]
  exact ⟨⟨nonempty,cmp⟩,links⟩

theorem deterministic {img root flags n m a b}
    (l : derive img root flags n = some a) (r : derive img root flags m = some b) : a = b := by
  simp [derive,guard,Option.bind_eq_some_iff] at l r
  obtain ⟨w,ns,run,p,coll,_,rfl⟩ := l
  obtain ⟨w',ns',run',p',coll',_,rfl⟩ := r
  have l := ThorFrontClosure.stable run (max n m) (Nat.le_max_left _ _)
  have r := ThorFrontClosure.stable run' _ (Nat.le_max_right n _)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans r))
  cases Option.some.inj (coll.symm.trans coll')
  rfl

theorem forward {img root flags a b w ns p}
    (ok : verify img root flags a b = some (w,ns,p)) :
    derive img root flags (a.first.rows.length+1) = some a ∧ a = b := by
  obtain ⟨chk,c,_⟩ := components ok
  obtain ⟨x,y,co⟩ := fixed ok
  refine ⟨?_,x.trans y.symm⟩
  simp [derive,guard,ThorFrontClosure.fromReport chk,c,co,x.symm]

theorem recreate {img root flags n w ns p}
    (run : ThorFrontClosure.compute img root flags n = some (w,ns))
    (built : collect w.catalog = some p) (ok : coherent w ns p = true) :
    verify img root flags (canonical w ns p) (canonical w ns p) = some (w,ns,p) := by
  simp [ThorFrontClosure.compute,guard,Option.bind_eq_some_iff] at run
  obtain ⟨v,d,dirs,hs,headers,c,raw,world,walked⟩ := run
  have same : w.catalog = c := by
    simp only [assemble,bind,Option.bind_eq_some_iff] at world
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := world
    cases eq
    rfl
  have path : w.catalog.hs = hs := by
    rw [same]
    simp [ThorFrontCatalog.read,Option.bind_eq_some_iff] at raw
    obtain ⟨_,_,rfl⟩ := raw
    rfl
  simp only [coherent,Bool.and_eq_true] at ok
  have chk : check img root flags (canonical w ns p).first = some (w,ns) := by
    have count : (canonical w ns p).first.rows.length = ns.length := by simp [canonical]
    have listed : (canonical w ns p).first.paths = ThorFrontGraph.filesOf hs :=
      congrArg ThorFrontGraph.filesOf path
    have nonempty : ns ≠ [] := by simpa using ok.1.1
    simp [check,guard,v,dirs,headers,listed,raw,world,count,ThorFrontClosure.tight walked,
          nonempty,ok.1.2]
  have yes : agree p (expected w.catalog p).trace ns (canonical w ns p).first.paths
      (canonical w ns p).first = true := by
    simp only [agree,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨trivial,ok.1.2⟩,ok.2⟩
  have data : (canonical w ns p).data = expected w.catalog p := rfl
  have again : (canonical w ns p).again = (canonical w ns p).first := rfl
  simp [verify,guard,chk,built,reports,data,again,yes]

-- Equality of the complete observations, including order and negative
-- answers. Existence of a successful native execution is a separate goal.
theorem equivalence (img root flags a b) :
    ThorFrontUnified.accepts img root flags a b = true ↔
    (∃ fuel, derive img root flags fuel = some a) ∧ a = b := by
  unfold ThorFrontUnified.accepts
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨w,ns,p⟩,ok⟩
    obtain ⟨x,y⟩ := forward ok
    exact ⟨⟨_,x⟩,y⟩
  · rintro ⟨⟨n,ok⟩,rfl⟩
    simp [derive,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨w,ns,run,p,built,good,rfl⟩ := ok
    exact ⟨_,recreate run built good⟩

end ThorFrontCanonical
