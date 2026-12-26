import ThorSemanticCalls
import ThorElabFields

/- Close the layout table over the actual declaration graph. A query
   names a type, never a guessed byte count or a precomputed field list.
   Unknown targets and exhausted inline expansion have no answer. -/
namespace ThorSemanticLayout
open ThorFrontCatalog
open ThorFrontInfer (Ty)
open ThorElabLayout (Size ABI Field Position)
open ThorFrontDiscovery (Image)
open ThorSemanticCalls (infer)

def target (img : Image) : Option ABI :=
  if ["arm64","amd64"].contains img.arch then some ⟨{word := .w64},16⟩ else none

-- Logical cells describe the value, not the number of native words.
-- An opaque descriptor is one leaf. A view carries the 8.4 place encoding.
def descriptor (abi : ABI) (words : Nat) : Size := ⟨abi.cfg.bytes * words,abi.cfg.bytes,1⟩

def leaf (abi : ABI) (t : Ty) :=
  match t with
  | .atom "string" false => some (descriptor abi 2)
  | .atom "cstring" false => some (descriptor abi 1)
  | .wrap "[dynamic]" _ => some (descriptor abi 5)
  -- The resolved callback shape carries a logical three-cell handle
  -- while the native procedure reference occupies one word.
  | .wrap k _ => if k.startsWith "proc:" || k.startsWith "fn:" then
      some ⟨abi.cfg.bytes,abi.cfg.bytes,3⟩ else ThorElabLayout.primitive abi t
  | .mapOf .. => some (descriptor abi 4)
  | _ => ThorElabLayout.primitive abi t

abbrev Answer := Size × List Position

def place (native : Bool) (fs : List Field) : Answer :=
  if native then ThorElabLayout.push {} {} [] fs
  else (ThorElabLayout.size {} fs,ThorElabLayout.positions {} {} fs)

theorem placement (fs) : place true fs = place false fs := ThorElabLayout.layout {} fs

def recordOf (w : World) (lower : Ty → Option Answer) (t : Ty) : Option (List Field) := do
  let fs ← ThorFrontStructure.fields w.records t
  fs.mapM fun f => do
    let (sz,_) ← lower f.ty
    return ⟨f.name,f.ty,sz⟩

def layout (native : Bool) (abi : ABI) (w : World) : Nat → Ty → Option Answer
  | 0,_ => none
  | n+1,t => do
    let lower := layout native abi w n
    if let .nominal _ u := t then return ← lower u
    if let some sz := leaf abi t then return (sz,[])
    if let .wrap k elem := t then
      let count ← ThorLocalTyping.arrayLength k
      return (ThorElabLayout.array count (← lower elem).1,[])
    return place native (← recordOf w lower t)

theorem same (abi w n) : layout true abi w n = layout false abi w n := by
  induction n with
  | zero => funext t; rfl
  | succ n ih =>
    funext t
    simp only [layout,ih,funext placement]

theorem fieldList {w lower t fs} (ok : recordOf w lower t = some fs) :
    ∃ src, ThorFrontStructure.fields w.records t = some src ∧
      src.map (fun f => (f.name,f.ty)) = fs.map (fun f => (f.name,f.ty)) ∧
      ∀ f ∈ fs, ∃ ps, lower f.ty = some (f.size,ps) := by
  obtain ⟨src,h,all⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨src,h,?_⟩
  clear ok h
  induction src generalizing fs with
  | nil => simp at all; subst fs; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at all
    obtain ⟨f,⟨⟨z,ps⟩,hit,eq⟩,ys,rest,eq'⟩ := all
    cases eq; cases eq'
    obtain ⟨keys,valid⟩ := ih rest
    exact ⟨by simp [keys],fun g m => by
      rcases List.mem_cons.mp m with rfl|tail
      · exact ⟨ps,hit⟩
      · exact valid _ tail⟩

theorem declared {c w site shape} (built : assemble c = some w)
    (hit : w.records.lookup site = some shape) :
    ∃ d ∈ c.ds, ThorFrontFiles.active c.flags d.path ∧ record c d = some (site,shape) := by
  simp only [assemble,bind,Option.bind_eq_some_iff] at built
  obtain ⟨rs,parsed,_,_,_,_,_,_,_,_,eq⟩ := built
  cases eq
  change rs.lookup site = some shape at hit
  obtain ⟨d,found,ok⟩ := (ThorFrontPackage.image parsed _).mp (ThorSemanticCalls.found hit)
  simp only [List.mem_filter] at found
  exact ⟨d,found.1.1,found.1.2,ok⟩

theorem offsets {fs : List Field} {p} (mem : p ∈ (place true fs).2) :
    p.byte + p.field.size.bytes ≤ (place true fs).1.bytes ∧
    p.cell + p.field.size.cells ≤ (place true fs).1.cells := by
  rw [placement] at mem ⊢
  have limits := ThorElabLayout.bounded {} {} fs p mem
  exact ⟨Nat.le_trans limits.1 (ThorElabLayout.fits _ _),limits.2⟩

def outputs (native : Bool) (abi : ABI) (w : World) (depth : Nat)
    (k : ThorFrontApply.Key) (b : Body) : Option (List (Output × Size)) := do
  let os ← ThorFrontResults.instantiate k.env b.results
  os.mapM fun o => do return (o,(← layout native abi w depth o.ty).1)

theorem results (abi w n k b) : outputs true abi w n k b = outputs false abi w n k b := by
  simp only [outputs,same]

theorem resultAt {abi w depth k b os} {i : Nat} {o : Output}
    (mapped : outputs true abi w depth k b = some os)
    (atSlot : b.results[i]? = some o) :
    ∃ (y : Output) (size : Size) (ps : List Position), os[i]? = some (y,size) ∧ y.label = o.label ∧
      ThorFrontInfer.substitute k.env o.ty = some y.ty ∧
      layout false abi w depth y.ty = some (size,ps) := by
  rw [results] at mapped
  obtain ⟨xs,sub,all⟩ := Option.bind_eq_some_iff.mp mapped
  obtain ⟨y,mem,label,ty⟩ := (ThorFrontResults.slot sub).2 _ _ atSlot
  refine ⟨y,?_⟩
  clear mapped sub atSlot
  induction xs generalizing os i with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at all
    obtain ⟨v,⟨⟨size,ps⟩,hit,eq⟩,vs,rest,eq'⟩ := all
    cases eq; cases eq'
    cases i with
    | zero => simp at mem; subst x; exact ⟨_,ps,rfl,label,ty,hit⟩
    | succ j => exact ih (os := vs) (i := j) rest mem

end ThorSemanticLayout
