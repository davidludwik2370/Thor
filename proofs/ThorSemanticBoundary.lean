import ThorSemanticProgram

/- Derive the table of ordered physical results for exactly the keys of
   the lexical/typed graph. The emitter cannot choose a different layout
   for a call or relabel a named result. -/
namespace ThorSemanticBoundary
open ThorSemanticCalls (infer)
open ThorSemanticLayout (target outputs layout)
open ThorFrontCatalog (World Body Output)
open ThorFrontApply (Key)
open ThorFrontBodies (Nodes Reached)
open ThorFrontDiscovery (Image)
open ThorFrontFiles (Flags)
open ThorSemanticScope (Files project)
open ThorElabLayout (Size ABI)

abbrev Results := List (Output × Size)
abbrev Signatures := List (Key × Results)

def details (native : Bool) (abi : ABI) (w : World) (depth : Nat) (key : Key) :
    Option (Key × Results) := do
  let b ← w.bodies.find? (·.start == key.proc)
  return (key,← outputs native abi w depth key b)

def derive (native : Bool) (img : Image) (root : String) (flags : Flags) (fuel limit depth : Nat) :
    Option (World × Nodes × Files × Signatures) := do
  let (w,ns,fs) ← infer img root flags fuel limit
  let abi ← target img
  let table ← (ns.map Prod.fst).mapM (details native abi w depth)
  return (w,ns,fs,table)

theorem equal (img root flags n m depth) :
    derive true img root flags n m depth = derive false img root flags n m depth := by
  have same : details true = details false := by
    funext a w j k
    simp only [details,ThorSemanticLayout.results]
  simp only [derive,same]

theorem inputs {img root flags n m depth w ns fs table}
    (ok : derive true img root flags n m depth = some (w,ns,fs,table)) :
    infer img root flags n m = some (w,ns,fs) ∧
    ∃ abi, target img = some abi ∧
      (ns.map Prod.fst).mapM (details true abi w depth) = some table := by
  simp [derive,Option.bind_eq_some_iff] at ok
  obtain ⟨x,y,z,h,a,ha,t,r,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨h,a,ha,by simpa using r⟩

theorem order {abi w depth keys table}
    (ok : List.mapM (details true abi w depth) keys = some table) :
    table.map Prod.fst = keys := by
  induction keys generalizing table with
  | nil => simp at ok; subst table; rfl
  | cons k ks ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,tail,r,e⟩ := ok
    simp [details,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    cases e
    simp [ih r]

theorem exact {img root flags n m depth w ns fs table}
    (ok : derive true img root flags n m depth = some (w,ns,fs,table)) :
    (table.map Prod.fst).Nodup ∧ ∀ k, k ∈ table.map Prod.fst ↔ Reached w k := by
  obtain ⟨inf,_,_,rows⟩ := inputs ok
  rw [order rows]
  have closed := ThorSemanticCalls.closure inf
  exact ⟨closed.1,closed.2.2⟩

theorem result {img root flags n m depth w ns fs table k rs}
    (ok : derive true img root flags n m depth = some (w,ns,fs,table))
    (mem : (k,rs) ∈ table) :
    ∃ abi b, target img = some abi ∧ b ∈ w.bodies ∧ b.start = k.proc ∧
      ∀ (i : Nat) (o : Output), b.results[i]? = some o →
      ∃ (y : Output) (sz : Size) (ps : List ThorElabLayout.Position), rs[i]? = some (y,sz) ∧ y.label = o.label ∧
        ThorFrontInfer.substitute k.env o.ty = some y.ty ∧ layout false abi w depth y.ty = some (sz,ps) := by
  obtain ⟨_,abi,chosen,rows⟩ := inputs ok
  obtain ⟨key,_,h⟩ := (ThorFrontPackage.image rows _).mp mem
  simp [details,Option.bind_eq_some_iff] at h
  obtain ⟨b,found,res,rfl⟩ := h
  exact ⟨abi,b,chosen,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,
    fun _ _ atSlot => ThorSemanticLayout.resultAt res atSlot⟩

-- A change to any observed lookup, type, substitution, operand order
-- or indirect plan cannot describe this same derivation.
theorem comparison {img root flags n m depth w ns fs table}
    (ok : derive true img root flags n m depth = some (w,ns,fs,table))
    (a b : ThorFrontUnified.Run) :
    ThorFrontUnified.accepts img root flags a b ↔
      a = ThorFrontCanonical.canonical w ns (project fs) ∧ b = a := by
  have replay := ThorSemanticCalls.observer (inputs ok).1
  constructor
  · intro accepted
    obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨actual,pair⟩ := ThorFrontCanonical.forward pass
    exact ⟨ThorFrontCanonical.deterministic actual (ThorFrontCanonical.forward replay).1,pair.symm⟩
  · rintro ⟨rfl,rfl⟩
    simp [ThorFrontUnified.accepts,replay]

-- Any successful local scan of an active source uses exactly the
-- grammar instance, bindings input and marks in that project's file slot.
-- This is a compatibility result. A project with imports may require
-- inter-file effects beyond this local scan.
theorem sameFile {img root flags n m depth w ns fs table i h}
    (ok : derive true img root flags n m depth = some (w,ns,fs,table))
    (pos : w.catalog.hs[i]? = some h) (on : h.active = true)
    (pass : ThorSemanticProgram.scan h.source.name h.source.raw = some (.ok ())) :
    ∃ p d f, fs[i]? = some (some (ThorFrontProject.index w.catalog i p,d)) ∧
      f = ThorSemanticSites.File.mk h.source.raw (ThorSyntaxPacket.assemble (p,d))
        (ThorFrontResolve.observe p.input) ∧
      ThorSemanticSites.directError f = none ∧
      ∀ j < f.w.length, ∀ q ∈ ThorSemanticProgram.required f j,
        ThorSemanticProgram.check h.source.name h.source.raw q = some (.ok ()) := by
  obtain ⟨f,read,_,noError,all⟩ := ThorSemanticProgram.reviewed pass
  obtain ⟨p,d,parsed,marks,_,atSlot,_⟩ :=
    ThorSemanticScope.active (ThorSemanticCalls.inputs (inputs ok).1).2.1 pos on
  obtain ⟨u,v,syntaxOk,det,same,_⟩ := ThorSemanticSites.provenance read
  cases Option.some.inj (parsed.symm.trans syntaxOk)
  cases Option.some.inj ((ThorFrontGrammar.positionsExact.mpr marks).symm.trans
    (ThorFrontGrammar.positionsExact.mpr det))
  exact ⟨p,d,f,atSlot,same,noError,all⟩

end ThorSemanticBoundary
