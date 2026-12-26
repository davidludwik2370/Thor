import ThorFrontBodies

namespace ThorFrontCompose
open ThorFrontCatalog ThorFrontApply ThorFrontFiles ThorFrontDiscovery ThorFrontDispatch
open ThorFrontExpr ThorFrontBodies

structure Row where
  proc : Location
  subst : List (String × String)
  calls : List Observation
  facts : List Fact
  links : List (Nat × Location)
  via : List Observation
  deriving Repr, DecidableEq

structure Report where
  paths : List (String × Bool)
  rows : List Row
  deriving Repr, DecidableEq

def link (row : Row) (ref : Nat × Location) :=
  decide ((row.links.filter (fun l => l.1 == ref.1)) = [ref])

def agrees (k : Key) (t : Trace) (row : Row) :=
  decide (row.proc = k.proc ∧ row.subst = renderEnv k.env ∧
    row.calls = t.uses.map (projectUse k) ∧ row.facts = t.facts ∧ row.via = t.via.map Indirect.observed) &&
    ((t.refs.all (link row) && row.links.all (t.refs.contains ·)) && t.via.all (validPlan k))

def compareRows : Nodes → List Row → Bool
  | [],[] => true
  | (k,t)::ns,r::rs => agrees k t r && compareRows ns rs
  | _,_ => false

theorem aligned {ns rs} (ok : compareRows ns rs = true) :
    ns.length = rs.length ∧ (∀ k t, (k,t) ∈ ns → ∃ r ∈ rs, agrees k t r) ∧
      ∀ r ∈ rs, ∃ k t, (k,t) ∈ ns ∧ agrees k t r := by
  induction ns generalizing rs with
  | nil => cases rs <;> simp_all [compareRows]
  | cons p tail ih =>
    obtain ⟨k,t⟩ := p
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [compareRows,Bool.and_eq_true] at ok
      obtain ⟨len,left,right⟩ := ih ok.2
      refine ⟨by simp [len],?_,?_⟩
      · intro key tr m
        rcases List.mem_cons.mp m with eq|hit
        · cases eq; exact ⟨r,by simp,ok.1⟩
        obtain ⟨row,mem,h⟩ := left key tr hit
        exact ⟨row,.tail _ mem,h⟩
      · intro row m
        rcases List.mem_cons.mp m with eq|hit
        · subst row; exact ⟨k,t,by simp,ok.1⟩
        obtain ⟨a,b,mem,h⟩ := right row hit
        exact ⟨a,b,.tail _ mem,h⟩

def check (img : Image) (root : String) (flags : Flags) (r : Report) : Option (World × Nodes) := do
  guard (valid img)
  let dirs ← ThorFrontGraph.packages img root
  let hs ← ThorFrontGraph.headers img dirs
  guard (decide (r.paths = ThorFrontGraph.filesOf hs))
  let c ← read hs flags
  let w ← assemble c
  let ns ← walk w (r.rows.length+1) (roots w) []
  guard (!ns.isEmpty && compareRows ns r.rows)
  return (w,ns)

def accepts (img root flags report) := (check img root flags report).isSome

theorem certificate {img root flags report w ns}
    (ok : check img root flags report = some (w,ns)) :
    ∃ dirs hs c, ThorFrontGraph.packages img root = some dirs ∧
      (∀ p, p ∈ dirs ↔ ThorFrontWalk.Reached (graph img) root p) ∧
      ThorFrontGraph.headers img dirs = some hs ∧
      report.paths = ThorFrontGraph.filesOf hs ∧ read hs flags = some c ∧
      assemble c = some w ∧ (ns.map Prod.fst).Nodup ∧ Closed w ns ∧
      (∀ k, k ∈ ns.map Prod.fst ↔ Reached w k) ∧ compareRows ns report.rows := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,dirs,paths,hs,headers,listing,c,raw,world,built,nodes,walked,⟨_,rows⟩,rfl,rfl⟩ := ok
  obtain ⟨nd,closed,exactly⟩ := exactKeys walked
  exact ⟨dirs,hs,c,paths,(ThorFrontWalk.exactDirs paths).2.2,headers,listing,raw,built,
    nd,closed,exactly,rows⟩

-- Every reported plan has an independently checked producer, and the
-- selected specialization is itself present even for a recursive call.
theorem called {img root flags report w ns row obs}
    (ok : check img root flags report = some (w,ns))
    (member : row ∈ report.rows) (site : obs ∈ row.calls) :
    ∃ k tr b u, (k,tr) ∈ ns ∧ b ∈ w.bodies ∧ b.start = k.proc ∧
      u ∈ tr.uses ∧ dispatch w b.owner k u.call = some u ∧
      obs = projectUse k u ∧ ∃ t r, (next k u,t) ∈ ns ∧ r ∈ report.rows ∧ agrees (next k u) t r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,closed,_,alignedRows⟩ := certificate ok
  obtain ⟨_,left,right⟩ := aligned alignedRows
  obtain ⟨k,tr,seen,good⟩ := right row member
  obtain ⟨parsed,children⟩ := closed k tr seen
  obtain ⟨b,hb,entry,_,_,_,_,all⟩ := ThorFrontBodies.checked parsed
  simp [agrees] at good
  rw [good.1.2.2.1] at site
  obtain ⟨u,used,rfl⟩ := List.mem_map.mp site
  obtain ⟨⟨j,t⟩,found,e⟩ := List.mem_map.mp (children u used)
  change j = next k u at e
  subst j
  obtain ⟨r,listed,checkedRow⟩ := left _ _ found
  exact ⟨k,tr,b,u,seen,hb,entry,used,all _ used,rfl,t,r,found,listed,checkedRow⟩

theorem exactFacts {k t row} (ok : agrees k t row = true) :
    row.facts = t.facts ∧ row.via = t.via.map Indirect.observed ∧ ∀ ref ∈ t.refs,
      row.links.filter (fun l => l.1 == ref.1) = [ref] := by
  simp [agrees,link] at ok
  exact ⟨ok.1.2.2.2.1,ok.1.2.2.2.2,by simpa using ok.2.1.1⟩

theorem exactLinks {k t row} (ok : agrees k t row = true) (ref : Nat × Location) :
    ref ∈ row.links ↔ ref ∈ t.refs := by
  constructor
  · simp only [agrees,Bool.and_eq_true,List.all_eq_true] at ok
    intro h
    exact List.contains_iff_mem.mp (ok.2.1.2 ref h)
  · intro h
    have only := (exactFacts ok).2.2 ref h
    have mem : ref ∈ row.links.filter (fun l => l.1 == ref.1) := by rw [only]; simp
    exact (List.mem_filter.mp mem).1

-- Every declared ordinary default in a reached body has a typed
-- constant at its precise source span in the corresponding native row.
theorem reportedDefaults {img root flags report w ns row}
    (ok : check img root flags report = some (w,ns)) (member : row ∈ report.rows) :
    ∃ k tr b, (k,tr) ∈ ns ∧ b ∈ w.bodies ∧ b.start = k.proc ∧ admitted b k.env ∧
      row.subst = renderEnv k.env ∧ ∀ f ∈ b.fallbacks, ∃ t v,
        ThorFrontInfer.substitute k.env f.ty = some t ∧
        ThorFrontConstant.eval k.env f.term = some v ∧ ThorFrontConstant.fits t v ∧
        Fact.mk f.lo f.hi "Default" "" (ThorFrontConstant.display v) ∈ row.facts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,closed,_,rows⟩ := certificate ok
  obtain ⟨k,tr,seen,h⟩ := (aligned rows).2.2 row member
  obtain ⟨b,mem,pos,allowed,all⟩ := checkedDefaults (closed k tr seen).1
  rw [(exactFacts h).1]
  simp [agrees] at h
  refine ⟨k,tr,b,seen,mem,pos,allowed,h.1.2.1,?_⟩
  intro f declared
  obtain ⟨fact,included,computed⟩ := all f declared
  obtain ⟨t,v,x,y,z,rfl⟩ := evaluatedDefault computed
  exact ⟨t,v,x,y,z,included⟩

-- The indirect plan names the formal or a local alias. Do not invent a
-- direct target when only the parameter signature is statically known.
theorem indirectPlan {img root flags report w ns row obs}
    (ok : check img root flags report = some (w,ns))
    (member : row ∈ report.rows) (site : obs ∈ row.via) :
    ∃ k tr i, (k,tr) ∈ ns ∧ i ∈ tr.via ∧ i.observed = obs ∧
      ThorFrontCallable.invoke i.handler (renderEnv k.env) obs.callSite i.symbol i.arguments = some obs ∧
      obs.plans = [⟨i.handler.site,row.subst,ThorFrontCallable.positions i.handler i.arguments⟩] ∧
      obs.inferred = ThorFrontCallable.inferred i.handler := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rows⟩ := certificate ok
  obtain ⟨k,tr,seen,h⟩ := (aligned rows).2.2 row member
  rw [(exactFacts h).2.1] at site
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp site
  simp [agrees,validPlan] at h
  have invoked := h.2.2 i mem
  obtain ⟨_,_,plans,_,res⟩ := ThorFrontCallable.invocation invoked
  exact ⟨k,tr,i,seen,mem,rfl,invoked,by rw [h.1.2.1,plans],res⟩

-- The location in a native plan must identify an actual body parsed
-- from an active file. The target row carries exactly the plan's bindings.
theorem selectedBody {img root flags report w ns row obs plan}
    (ok : check img root flags report = some (w,ns))
    (member : row ∈ report.rows) (site : obs ∈ row.calls) (choice : plan ∈ obs.plans) :
    ∃ dirs hs c d h i group body child,
      ThorFrontGraph.packages img root = some dirs ∧ ThorFrontGraph.headers img dirs = some hs ∧
      read hs flags = some c ∧ (h,i) ∈ hs.zipIdx ∧ h.active ∧ readFile h i = some group ∧
      d ∈ group ∧ active c.flags d.path ∧ procedure c d = some body ∧
      body.start = plan.procedure ∧ child ∈ report.rows ∧
      child.proc = plan.procedure ∧ child.subst = plan.substitutions := by
  obtain ⟨dirs,hs,c,paths,_,headers,_,raw,built,_⟩ := certificate ok
  obtain ⟨k,tr,owner,u,_,_,_,_,resolved,rfl,t,r,_,listed,good⟩ := called ok member site
  obtain ⟨_,_,b,_,_,_,_,present,pos,_⟩ := winner resolved
  obtain ⟨d,mem,on,proc⟩ := origin built present
  obtain ⟨h,i,group,atIndex,enabled,parsed,inside⟩ := provenance raw mem
  simp only [projectUse,List.mem_singleton] at choice
  subst plan
  simp [agrees] at good
  exact ⟨dirs,hs,c,d,h,i,group,b,r,paths,headers,raw,atIndex,enabled,parsed,inside,on,proc,
    pos,listed,good.1.1,good.1.2.1⟩

end ThorFrontCompose
