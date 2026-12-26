import ThorFrontCompose

/- Resolve a finite chain of calls in a source-checked project. Locals use
   declaration offsets, not names. A fixed target keeps its original file.
   Entry parameters remain symbolic until a caller supplies an argument. -/
namespace ThorFrontTargets
open ThorFrontApply ThorFrontCatalog ThorFrontExpr ThorFrontBodies ThorFrontFiles
open ThorFrontFlow

def fields (b : Body) : List Location := b.fields.map fun f => (b.start.1,f.1)

def plug (caller : Store) (site : Location) (params : List Location) :
    Origin → List Origin
  | .fixed p => [.fixed p]
  | .formal p => fetch caller (.argument site (params.idxOf p))

def instantiate (caller : Store) (site : Location) (b : Body) (callee : Store) : Store :=
  callee.flatMap fun (k,o) => (plug caller site (fields b) o).map (k,·)

theorem origin {before site b after k v} : (k,Origin.fixed v) ∈ instantiate before site b after ↔
    (k,Origin.fixed v) ∈ after ∨
    ∃ pos, (k,Origin.formal pos) ∈ after ∧
      (.argument site ((fields b).idxOf pos),.fixed v) ∈ before := by
  simp [instantiate,List.mem_flatMap]
  constructor
  · rintro ⟨_,o,m,p,rfl⟩
    cases o with
    | fixed q => simp [plug] at p; subst q; exact .inl m
    | formal q => exact .inr ⟨q.1,q.2,m,member.mp p⟩
  · rintro (m|⟨p,j,m,g⟩)
    · exact ⟨k,.fixed v,m,by simp [plug],rfl⟩
    · exact ⟨k,.formal (p,j),m,member.mpr g,rfl⟩

theorem substitutePath {s t x y : Store} (hs : s ⊆ t) (hx : x ⊆ y) (site b) :
    instantiate s site b x ⊆ instantiate t site b y := by
  intro p h
  obtain ⟨⟨k,o⟩,m,r⟩ := List.mem_flatMap.mp h
  obtain ⟨q,a,g⟩ := List.mem_map.mp r
  refine List.mem_flatMap.mpr ⟨(k,o),hx m,List.mem_map.mpr ⟨q,?_,g⟩⟩
  cases o with
  | fixed => exact a
  | formal => exact member.mpr (hs (member.mp a))

structure Frame where
  key : Key
  trace : Trace
  store : Store

structure Hop where
  site : Location
  child : Key

def follows (key : Key) (trace : Trace) (s : Store) (hop : Hop) :=
  (s.contains (.direct hop.site,.fixed hop.child.proc) &&
    trace.uses.any fun u => decide (u.call.pos = hop.site ∧ next key u = hop.child)) ||
  (hop.child.env.isEmpty && s.contains (.call hop.site,.fixed hop.child.proc))

def lookupFrame (w : World) (ns : Nodes) (key : Key) : Option (Body × Trace) := do
  let b ← w.bodies.find? (·.start == key.proc)
  let t ← ns.lookup key
  return (b,t)

def descend (w : World) (ns : Nodes) (limit : Nat) : List Hop → Frame → Option Frame
  | [],f => some f
  | h::tail,f => do
    guard (follows f.key f.trace f.store h)
    let (b,t) ← lookupFrame w ns h.child
    let child ← summary limit t.flow
    descend w ns limit tail ⟨h.child,t,instantiate f.store h.site b child⟩

-- Concrete finite paths choose one execution of the projected body at
-- each edge. A child can use only its own formals and the values observed
-- at this edge. No assumption about the number of loop iterations.
inductive Path (w : World) (ns : Nodes) : List Hop → Frame → Frame → Prop where
  | nil : Path w ns [] f f
  | step : follows k tr s h → lookupFrame w ns h.child = some (b,t) →
      Runs t.flow [] e x → (e = .normal ∨ e = .done) →
      Path w ns tail ⟨h.child,t,instantiate s h.site b x⟩ out →
      Path w ns (h::tail) ⟨k,tr,s⟩ out

theorem chain {w ns limit hops k tr s a out result}
    (ok : descend w ns limit hops ⟨k,tr,a⟩ = some result)
    (smaller : s ⊆ a) (path : Path w ns hops ⟨k,tr,s⟩ out) :
    out.key = result.key ∧ out.trace = result.trace ∧ out.store ⊆ result.store := by
  induction hops generalizing k tr s a with
  | nil =>
    cases path
    cases ok
    exact ⟨rfl,rfl,smaller⟩
  | cons h tail ih =>
    cases path with
    | step _ entry run exit rest =>
      simp [descend,entry,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,child,closed,checked⟩ := ok
      exact ih checked (substitutePath smaller (covered closed run exit) _ _) rest

def resolve (w : World) (ns : Nodes) (limit : Nat) (root : Key) (hops : List Hop) :
    Option Frame := do
  let (_,t) ← lookupFrame w ns root
  let base ← summary limit t.flow
  descend w ns limit hops ⟨root,t,base⟩

theorem sound {w ns limit root hops result b t e x out}
    (ok : resolve w ns limit root hops = some result)
    (entry : lookupFrame w ns root = some (b,t))
    (run : Runs t.flow [] e x) (exit : e = .normal ∨ e = .done)
    (path : Path w ns hops ⟨root,t,x⟩ out) :
    out.key = result.key ∧ out.trace = result.trace ∧ out.store ⊆ result.store := by
  simp [resolve,entry,Option.bind_eq_some_iff] at ok
  obtain ⟨base,h,g⟩ := ok
  exact chain g (covered h run exit) path

open ThorFrontCompose

def project (img : ThorFrontDiscovery.Image) (root : String) (flags : Flags) (native : Report)
    (limit : Nat) (key : Key) (hops : List Hop) : Option Store := do
  let (w,ns) ← ThorFrontCompose.check img root flags native
  let result ← resolve w ns limit key hops
  return result.store

-- Successful source comparison supplies the starting frame. The native
-- report does not get to supply its own set of possible runtime targets.
theorem projected {img root flags native limit key hops store}
    (ok : project img root flags native limit key hops = some store) :
    ∃ w ns b t row, ThorFrontCompose.check img root flags native = some (w,ns) ∧
      lookupFrame w ns key = some (b,t) ∧ row ∈ native.rows ∧ agrees key t row ∧
      ∀ e x out, Runs t.flow [] e x → (e = .normal ∨ e = .done) →
        Path w ns hops ⟨key,t,x⟩ out → out.store ⊆ store := by
  simp [project,Option.bind_eq_some_iff] at ok
  obtain ⟨w,ns,h,f,r,rfl⟩ := ok
  have source := r
  simp [resolve,Option.bind_eq_some_iff] at source
  obtain ⟨b,t,entry,_⟩ := source
  have hit := entry
  simp [lookupFrame,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rows⟩ := certificate h
  obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp hit.2
  have mem : (key,t) ∈ ns := by rw [eq]; simp
  obtain ⟨row,listed,active⟩ := (aligned rows).2.1 key t mem
  exact ⟨w,ns,b,t,row,h,entry,listed,active,fun _ _ _ run exit path =>
    (sound r entry run exit path).2.2⟩

end ThorFrontTargets
