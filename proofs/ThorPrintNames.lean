import ThorSemanticBoundary

/- Compute the link view from the emitted files. Neither an expected
   manifest nor a proposed renaming can direct name or type resolution. -/
namespace ThorPrintNames
open ThorFrontFiles (Location Flags)
open ThorFrontCatalog (World)
open ThorFrontDiscovery (Image)
open ThorFrontProject (Answers replay sites resolve)
open ThorSemanticScope (Files project)
open ThorSemanticBoundary (Signatures derive)
open ThorSemanticLayout (target layout)
open ThorElabLayout (ABI)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

-- Package identity, private owner (if any), reflected spelling.
abbrev Symbol := String × Option Nat × String
def symbol (d : ThorFrontCatalog.Raw) : Symbol :=
  (d.pkg,if d.localOnly then some d.site.1 else none,d.name)

def symbols (w : World) := (w.catalog.ds.filter
  (fun d => ThorFrontFiles.active w.catalog.flags d.path)).map symbol

-- Include spelling and role edges. A shadowing declaration with the same
-- type still has a distinct binding slot in links.
abbrev Node := String × String × String × Int × Option Nat × ThorIndexFrontend.Edges Nat
local instance : DecidableEq Node := by unfold Node; infer_instance
def syntaxOf (fs : Files) := (project fs).map fun file => file.map fun i =>
  i.wire.zip i.edges |>.map fun (r,links) => ((r.kind,r.name,r.op,r.mode,r.parent,links) : Node)

-- Generic definitions carry their parameter and field spellings. Only
-- instantiated types have offsets. Ask for all non-parametric records too.
def physical (abi : ABI) (w : World) (depth : Nat) :=
  (w.records.filter (·.2.params.isEmpty)).mapM fun (name,_) => do
    let answer ← layout true abi w depth (.atom name false)
    pure (name,answer)

def spellings (w : World) := (w.catalog.hs.filter (·.active)).mapM fun h => do
  let ts ← ThorFrontLex.scan h.source.raw 0
  pure ((ThorFrontParse.join ts).map ThorInput.Token.text)

structure View where
  platform : String × String × ABI
  paths : List (String × Bool)
  names : List Symbol
  records : ThorFrontStructure.Table
  offsets : List (String × ThorSemanticLayout.Answer)
  tokens : List (List ThorInput.Bytes)
  shapes : List (Option (List Node))
  links : Answers
  calls : List ThorFrontCompose.Row
  results : Signatures
  deriving DecidableEq

def view (img : Image) (abi : ABI) (w : World) (ns : ThorFrontBodies.Nodes)
    (fs : Files) (table : Signatures) (ps : List (String × ThorSemanticLayout.Answer)) (ts : List (List ThorInput.Bytes)) : View :=
  let run := ThorFrontCanonical.canonical w ns (project fs)
  ⟨(img.system,img.arch,abi),run.first.paths,symbols w,w.records,ps,ts,syntaxOf fs,
    run.data.trace,run.first.rows,table⟩

def observe (img : Image) (root : String) (flags : Flags) (n m depth : Nat) : Option View := do
  let (w,ns,fs,table) ← derive true img root flags n m depth
  guard (w.catalog.hs.all fun h => !h.active || h.source.name.endsWith ".odin")
  let abi ← target img
  return view img abi w ns fs table (← physical abi w depth) (← spellings w)

theorem recovered {img root flags n m depth v} (ok : observe img root flags n m depth = some v) :
    ∃ w ns fs table abi ps ts, derive true img root flags n m depth = some (w,ns,fs,table) ∧
      target img = some abi ∧ physical abi w depth = some ps ∧ spellings w = some ts ∧
      v = view img abi w ns fs table ps ts ∧
      ∀ h ∈ w.catalog.hs, h.active = true → h.source.name.endsWith ".odin" = true := by
  simp [observe,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨w,ns,fs,table,found,good,abi,chosen,ps,hp,ts,ht,rfl⟩ := ok
  exact ⟨w,ns,fs,table,abi,ps,ts,found,chosen,hp,ht,rfl,fun h mem on => by simpa [on] using good h mem⟩

theorem linked {img root flags n m depth v} (ok : observe img root flags n m depth = some v) :
    ∃ w ns fs, derive true img root flags n m depth = some (w,ns,fs,v.results) ∧
      (∀ loc, loc ∈ sites (project fs) →
        (loc,resolve w.catalog (project fs) loc) ∈ v.links) ∧
      (∀ loc answer, (loc,answer) ∈ v.links →
        resolve w.catalog (project fs) loc = answer) ∧
      (∀ k, k ∈ v.results.map Prod.fst ↔ ThorFrontBodies.Reached w k) := by
  obtain ⟨w,ns,fs,table,abi,ps,ts,h,_,_,_,rfl,_⟩ := recovered ok
  exact ⟨w,ns,fs,h,fun _ mem => ThorFrontProject.covers mem,
    fun _ _ mem => ThorFrontProject.traced mem,(ThorSemanticBoundary.exact h).2⟩

theorem offsets {img root flags n m depth v key slots}
    (ok : observe img root flags n m depth = some v) (member : (key,slots) ∈ v.results) :
    ∃ w ns fs b, derive true img root flags n m depth = some (w,ns,fs,v.results) ∧
      b ∈ w.bodies ∧ b.start = key.proc ∧
      ∀ (i : Nat) (o : ThorFrontCatalog.Output), b.results[i]? = some o →
        ∃ (y : ThorFrontCatalog.Output) (size : ThorElabLayout.Size) (fields : List ThorElabLayout.Position), slots[i]? = some (y,size) ∧ y.label = o.label ∧
          ThorFrontInfer.substitute key.env o.ty = some y.ty ∧
          layout false v.platform.2.2 w depth y.ty = some (size,fields) := by
  obtain ⟨w,ns,fs,table,abi,ps,ts,h,habi,_,_,rfl,_⟩ := recovered ok
  obtain ⟨other,b,ha,inWorld,start,each⟩ := ThorSemanticBoundary.result h member
  cases Option.some.inj (habi.symm.trans ha)
  exact ⟨w,ns,fs,b,h,inWorld,start,each⟩

theorem record {img root flags n m depth v t answer}
    (ok : observe img root flags n m depth = some v) (row : (t,answer) ∈ v.offsets) :
    ∃ w ns fs, derive true img root flags n m depth = some (w,ns,fs,v.results) ∧
      layout false v.platform.2.2 w depth (.atom t false) = some answer := by
  obtain ⟨w,ns,fs,table,abi,ps,ts,h,_,hp,_,rfl,_⟩ := recovered ok
  obtain ⟨⟨name,info⟩,_,answerOk⟩ := (ThorFrontPackage.image hp _).mp row
  simp [Option.bind_eq_some_iff] at answerOk
  obtain ⟨yes,rfl⟩ := answerOk
  exact ⟨w,ns,fs,h,by rw [ThorSemanticLayout.same] at yes; exact yes⟩

-- A package-visible declaration conflicts with every file of that
-- package. Private declarations may reuse a spelling in different files.
def overlaps (a b : Symbol) : Bool :=
  a.1 == b.1 && a.2.2 == b.2.2 &&
    (a.2.1.isNone || b.2.1.isNone || a.2.1 == b.2.1)

def distinct : List Symbol → Bool
  | [] => true
  | x::xs => !(xs.any (overlaps x)) && distinct xs

def linkedNames (user generated : List Symbol) (v : View) :=
  decide (v.names.Perm (user ++ generated)) && distinct v.names &&
  generated.all (fun g => g.2.1.isSome && !user.any (overlaps g))

theorem privateFile {user generated v}
    (ok : linkedNames user generated v = true) {g} (added : g ∈ generated) :
    g ∈ v.names ∧ g.2.1.isSome = true ∧ ∀ u ∈ user, overlaps g u = false := by
  simp only [linkedNames,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have h := ok.2 g added
  exact ⟨ok.1.1.symm.subset (List.mem_append_right _ added),h.1,by simpa using h.2⟩

theorem reflected {user generated v} (ok : linkedNames user generated v = true) :
    ∀ u ∈ user, u ∈ v.names := by
  simp only [linkedNames,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun _ h => ok.1.1.symm.subset (List.mem_append_left _ h)

-- Rust starts from a path-derived ASCII stem and appends "x_" on
-- collision anywhere in the file, even inside comments and literals.
-- The byte bound is for structural recursion, independent of the hash.
def fresh (raw p : List Nat) : Nat → List Nat
  | 0 => p
  | n+1 => if p <:+: raw then fresh raw (p ++ [120,95]) n else p

theorem absent {raw p : List Nat} {fuel} (enough : raw.length < p.length + fuel) :
    ¬ fresh raw p fuel <:+: raw := by
  induction fuel generalizing p with
  | zero =>
    intro appears
    have bound := List.IsInfix.length_le appears
    simp only [fresh] at bound
    omega
  | succ n ih =>
    rw [fresh]
    split
    · apply ih
      simp
      omega
    · assumption

theorem generated (raw p tail : List Nat) :
    ¬ (fresh raw p (raw.length+1) ++ tail) <:+: raw := by
  intro mem
  have head := List.IsInfix.trans (List.prefix_append _ _).isInfix mem
  exact absent (by omega) head

end ThorPrintNames
