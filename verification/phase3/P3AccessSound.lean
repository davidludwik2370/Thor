import P3AccessProofs

namespace Production.Standard.Calls.Access
open PartC
set_option autoImplicit false

variable {fs out : Package} {g : Graph} {why : Reasons} {k : Key} {ps : List Site}

-- Closure is checked even if the static code would never execute.
-- Any finite path starting at a locked formal or local must produce a
-- diagnostic. The related source locations need not enumerate all paths.
theorem conflict {f : Function} {sites : List Site}
    (graph : demands fs = some g) (func : fs.lookup k.1 = some f)
    (root : (locks f).lookup k.2 = some sites) (locked : sites ≠ [])
    (req : Requires g k ps) : ∃ errors, reports fs = some errors ∧
      ∃ issue : Cause, (k.1,issue) ∈ errors ∧ issue.rule = "binding-slice" := by
  obtain ⟨table,eq,_,exactly⟩ := exactRequirements g
  have first : ∃ d ∈ g, d.source = k ∧ ∃ atUse tail, d.path table = some (atUse::tail) := by
    cases req with
    | direct edge => exact ⟨_,edge,rfl,_,_,rfl⟩
    | @via _ p t rest edge needs =>
      obtain ⟨trace,found⟩ := (exactly t).mpr ⟨rest,needs⟩
      exact ⟨_,edge,rfl,p,trace,by simp [Need.path,found]⟩
  obtain ⟨d,edge,origin,atUse,tail,path⟩ := first
  have hit : violation fs table d =
      some ⟨"check","binding-slice",d.here,sites.flatMap (· :: notes fs d tail)⟩ := by
    simp [violation,origin,func,root,locked,path,guard]
  let issue : Cause := ⟨"check","binding-slice",d.here,sites.flatMap (· :: notes fs d tail)⟩
  refine ⟨g.filterMap (fun x => (violation fs table x).map (x.source.1,·)),
    by simp [reports,graph,eq],issue,?_,rfl⟩
  exact List.mem_filterMap.mpr ⟨d,edge,by rw [hit,origin]; rfl⟩

theorem neverSilent {f : Function} {sites : List Site}
    (graph : demands fs = some g) (func : fs.lookup k.1 = some f)
    (root : (locks f).lookup k.2 = some sites) (locked : sites ≠ [])
    (req : Requires g k ps) (ok : checked fs = some out) :
    ∃ entry ∈ out, entry.1 = k.1 ∧ ∃ issue ∈ entry.2.errors, issue.rule = "binding-slice" := by
  obtain ⟨errors,known,issue,seen,reason⟩ := conflict graph func root locked req
  obtain ⟨before,after,placed,_⟩ := List.lookup_eq_some_iff.mp func
  have present : (k.1,f) ∈ fs := by rw [placed]; simp
  unfold checked at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,h,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj (h.symm.trans known)
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  refine ⟨_,List.mem_map.mpr ⟨_,present,rfl⟩,rfl,issue,List.mem_append.mpr (.inr ?_),reason⟩
  exact List.mem_filterMap.mpr ⟨_,seen,by simp⟩

-- Selection of a path must never alter a function's runtime code,
-- calling convention or the set of symbols seen by linking.
def emission (fs : Package) :=
  fs.map fun (key,f) => (key,f.head,f.code,f.printed,f.slices)

theorem preserves (ok : checked fs = some out) : emission out = emission fs := by
  unfold checked at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [emission,List.map_map,Function.comp_def]

end Production.Standard.Calls.Access
