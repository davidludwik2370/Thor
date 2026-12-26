import ThorParsedTerms

/- A compile-time helper is a closed, zero-argument thunk for a source
   occurrence in a particular enclosing specialization. Its body is
   reconstructed from the file and row, never loaded from a cache value.
   The conservative manifest includes every selected package and input,
   even an observed absence. -/
namespace ThorParsedJobs
open ThorParsedConstant
open ThorParsedChecks (sheet location)
open ThorParsedTerms (term routine)
open ThorFrontCatalog (Catalog)
open ThorFrontProject (Project)
open ThorFrontDiscovery (Header)
open ThorFrontResolve (spelling)
open ThorSemanticSites
open ThorStageCache (Key complete)
open ThorStageExecute (Resources Answer interrupt)
open ThorInput (Bytes)
open ThorTyped (Config)
open ThorParsedGraph (Entry)
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000

structure Settings where
  build : ThorReuse.Env
  settings : Config
  inputs : ThorReuse.Files
  events : Resources
  deriving DecidableEq

def path (h : Header) := spelling h.source.dir ++ [0] ++ spelling h.source.name
def units (c : Catalog) (o : Settings) : List ThorReuse.Unit :=
  c.hs.map fun h => ⟨path h,h.source.raw,
    (c.hs.filter fun a => h.imports.any fun imp => a.source.dir == imp.dir).map path,
    o.inputs.map Prod.fst⟩

def metadata (c : Catalog) : List Bytes :=
  [ [c.flags.length] ] ++ c.flags.map (fun kv => ((if kv.2 then 1 else 0) :: spelling kv.1)) ++
    c.hs.map (fun h => [if h.active then 1 else 0,if h.localOnly then 1 else 0])

def expression (c : Catalog) (p : Project) (f i : Nat) : Option Term := do
  let u ← sheet c p f
  term c p (c.hs.foldl (fun n h => n+h.source.raw.length) 1) f u i

def family (t : ThorFrontInfer.Ty) : ThorStageDemand.Family :=
  if t == .atom "string" false then .text else if t == .wrap "[]" int then .owned else .plain

def make (c : Catalog) (p : Project) (o : Settings) (f : Nat) (u : File)
    (i spec : Nat) (mandatory constant barrier : Bool) : Option Key := do
  let h ← c.hs[f]?
  let body := expression c p f i
  let fnCall := (routine c p f u i).any fun a => ThorParsedReview.fnAt a.2.1 a.2.2
  let ty := (body.map result).getD (.atom "?" false)
  let facts : ThorStageDemand.Facts :=
    {site := location f u i,explicitRun := mandatory,constant := constant,
     barrier := barrier,pureFn := fnCall,known := body.isSome,clean := body.isSome,
     resolved := body.isSome,family := family ty,noAlloc := family ty == .plain}
  return ⟨o.build,facts,⟨f,i,spec⟩,⟨[],[ty],fnCall,0,0,[]⟩,[],metadata c,path h,
    units c o,o.inputs,c.hs.map (fun a => (path a,o.settings))⟩

theorem identity {c p o f u i spec req const blocked k}
    (made : make c p o f u i spec req const blocked = some k) :
    k.env = o.build ∧ k.callee = ⟨f,i,spec⟩ ∧ k.facts.site = location f u i ∧
    k.facts.explicitRun = req ∧ k.facts.constant = const ∧ k.facts.barrier = blocked ∧
    k.files = o.inputs ∧ k.units = units c o ∧ k.captures = metadata c ∧
    k.regions = c.hs.map (fun a => (path a,o.settings)) := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp made
  cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dependencies {c p o f u i spec req const blocked k}
    (made : make c p o f u i spec req const blocked = some k) (ok : complete k)
    {r} (used : ThorStageCache.Uses k r) :
    (r,o.settings) ∈ k.regions ∧ ∃ a ∈ k.units, a.path = r ∧
      ∀ resource ∈ a.resources, ∃ data, (resource,data) ∈ o.inputs := by
  obtain ⟨⟨cfg,mem⟩,a,pos,eq,all⟩ := ThorStageCache.dependencies ok used
  obtain ⟨_,_,_,_,_,_,files,_,_,regions⟩ := identity made
  refine ⟨?_,a,pos,eq,files ▸ all⟩
  rw [regions] at mem ⊢
  obtain ⟨h,m,e⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨h,m,by simp_all only [Prod.mk.injEq]⟩

theorem distinct {c p o f u i x y req const blocked k l}
    (a : make c p o f u i x req const blocked = some k)
    (b : make c p o f u i y req const blocked = some l)
    (other : x ≠ y) : k ≠ l := by
  intro same
  have d := (identity a).2.1.symm.trans ((congrArg Key.callee same).trans (identity b).2.1)
  exact other (congrArg ThorTyped.Key.specialization d)

def produce (lowered : Bool) (c : Catalog) (p : Project) (o : Settings) (k : Key) : Answer :=
  match interrupt o.events with
  | some why => some (.error why)
  | none => do
    let t ← expression c p k.callee.packageId k.callee.declaration
    let v ← if lowered then run o.settings t else eval o.settings [] t
    if k.profile.results == [v.ty] then return .ok v
    return .error .malformed

theorem equivalent (c p o) : produce true c p o = produce false c p o := by
  funext k
  simp [produce,closed]

theorem interrupted {o : Settings} {why} (event : interrupt o.events = some why) (b c p k) :
    produce b c p o k = some (.error why) := by simp [produce,event]

theorem computed {c p o k v} (done : produce true c p o k = some (.ok v)) :
    interrupt o.events = none ∧ k.profile.results = [v.ty] ∧
      ∃ t, expression c p k.callee.packageId k.callee.declaration = some t ∧
        eval o.settings [] t = some v := by
  rw [equivalent] at done
  cases h : interrupt o.events with
  | some why => simp [produce,h] at done
  | none =>
    simp [produce,h,Option.bind_eq_some_iff] at done
    obtain ⟨t,b,w,x,g⟩ := done
    split at g <;> simp_all
end ThorParsedJobs
