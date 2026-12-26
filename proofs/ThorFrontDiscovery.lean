import ThorFrontWalk
import ThorFrontPackage
import ThorFrontRead

/- Relative directory paths in a finite snapshot of regular files. Each
   component is a spelling, not a supplied package ID. A collection root
   is a directory relative to the same snapshot. No host I/O in the model. -/
namespace ThorFrontDiscovery
open ThorInput (Bytes Tokens word identifier part)
open ThorFrontRead ThorFrontWalk

structure Entry where
  dir : String
  name : String
  raw : Bytes
  deriving DecidableEq, Repr

def Entry.key (e : Entry) := (e.dir,e.name)

structure Image where
  disk : List Entry
  overlay : List Entry := []
  collections : List (String × String) := []
  system : String
  arch : String
  testing : Bool := false

def valid (img : Image) :=
  decide (img.disk.map Entry.key).Nodup && decide (img.overlay.map Entry.key).Nodup &&
    decide (img.collections.map Prod.fst).Nodup

def files (img : Image) :=
  img.overlay ++ img.disk.filter fun e => !(img.overlay.map Entry.key).contains e.key

theorem replacement {img e} (h : e ∈ img.overlay) :
    e ∈ files img ∧ ∀ d ∈ files img, d.key = e.key → d ∈ img.overlay := by
  refine ⟨List.mem_append_left _ h, ?_⟩
  intro d hd eq
  rcases List.mem_append.mp hd with ok|disk
  · exact ok
  · have incl : e.key ∈ img.overlay.map Entry.key := List.mem_map.mpr ⟨e,h,rfl⟩
    have absent := (List.mem_filter.mp disk).2
    simp [eq,incl] at absent

def sourceName (s : String) :=
  (s.endsWith ".thor" || s.endsWith ".odin") && s.length > 5

-- Structural sorting keeps the entire certificate reducible in the kernel.
def insertBy (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y::insertBy le x ys

theorem inserted (le : α → α → Bool) (x : α) (xs : List α) :
    (insertBy le x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

def ordered (xs : List α) (le : α → α → Bool) := xs.foldr (insertBy le) []

theorem reordered (xs : List α) (le : α → α → Bool) :
    (ordered xs le).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (inserted le x (ordered xs le)).trans (List.Perm.cons x ih)

def listing (img : Image) (key : String) :=
  ordered ((files img).filter (fun e => e.dir == key && sourceName e.name))
    (fun a b => decide (a.name ≤ b.name))

theorem listed {img key e} : e ∈ listing img key ↔
    e ∈ files img ∧ e.dir = key ∧ sourceName e.name = true := by
  unfold listing
  rw [(reordered _ _).mem_iff]
  simp

def split (s : String) (c : Char) := (s.toList.splitOnP (· == c)).map String.ofList

def components (dir : String) := if dir.isEmpty then [] else split dir '/'

def reducePath : List String → List String → Option (List String)
  | dir,[] => some dir
  | dir,x::xs =>
    if x == "" || x == "." then reducePath dir xs
    else if x == ".." then
      if dir.isEmpty then none else reducePath dir.dropLast xs
    else if (word x).all (fun c => part c || c == 45 || c == 46) then
      reducePath (dir ++ [x]) xs
    else none

theorem trailing (base : List String) :
    reducePath base ["",".",""] = some base := by simp [reducePath]

theorem parent (base : List String) (child : String) :
    reducePath (base ++ [child]) [".."] = some base := by simp [reducePath]

def directory (img : Image) (dir path : String) : Option (String × String) := do
  let (base,rel) ← match split path ':' with
    | [rel] => some (dir,rel)
    | [key,rel] => do pure (← img.collections.lookup key,rel)
    | _ => none
  guard (!rel.isEmpty && !rel.startsWith "/")
  let parts ← reducePath (components base) (split rel '/')
  let name ← parts.getLast?
  return (String.intercalate "/" parts,name)

structure Edge where
  alias : String
  dir : String
  opened : Bool
  picks : List String
  deriving Repr, DecidableEq

def edges (img : Image) (dir : String) : Nat → Tokens → Option (List Edge × Tokens)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t::ts => do
    if !tok t "import" then return ([],t::ts)
    let a::rest := ts | none
    let star := tok a "*"
    let blank := tok a "_"
    let explicit := identifier a.text || blank
    let (p,tail) ← if star || explicit then do
        let p::tail := rest | none
        pure (p,tail)
      else pure (a,rest)
    guard (p.text.length > 2 && p.text.head? == some 34 && p.text.getLast? == some 34)
    -- The directory model consumes unescaped paths. Do not silently
    -- reinterpret escapes or convert UTF-8 bytes to separate scalars.
    guard (!p.text.contains 92 && !(p.text.take 3 == [34,34,34]))
    let path ← ThorFrontLex.decode p.text.tail.dropLast
    let (dest,basename) ← directory img dir path
    let sep::rest := tail | none
    let (picks,after) ← if tok sep "/" then do
        guard (!star)
        ThorPackage.selections rest
      else do
        guard (tok sep ";" && !blank)
        pure ([],rest)
    let (others,last) ← edges img dir fuel after
    let alias := if explicit then str a else basename
    return (⟨alias,dest,star,picks.map str⟩::others,last)

-- Header lines are consumed as bytes. Retain absolute byte offsets for
-- the following scan, even when the file contains CRLF.
def tags (c : ThorPackage.Config) (testing : Bool) (fuel : Nat) (raw : Bytes) :
    Option (Bool × Bool × Nat) := do
  let result ← ThorPackage.readTags c testing fuel (ThorFrontLex.initialOffset raw) (ThorFrontLex.headerBody raw)
  return (result.active,result.visibility == some true,result.offset)

structure Header where
  source : Entry
  active : Bool
  localOnly : Bool := false
  imports : List Edge := []
  body : Tokens := []
  deriving Repr

def inspect (img : Image) (e : Entry) : Option Header := do
  let c : ThorPackage.Config := ⟨[],[],word img.system,word img.arch⟩
  let file : ThorPackage.File :=
    ⟨word e.dir,word ((e.name.dropEnd 5).toString.toLower),e.name.endsWith ".odin",e.raw,true⟩
  if e.name.startsWith "." || !ThorPackage.fileEnabled c file then
    return { source := e, active := false }
  let (enabled,fileOnly,offset) ← tags c img.testing ((ThorFrontLex.headerBody e.raw).length+1) e.raw
  if !enabled then return { source := e, active := false }
  let pkg::name::semi::ts ← ThorFrontLex.scan (e.raw.drop offset) offset | none
  guard (tok pkg "package" && identifier name.text && tok semi ";")
  let (imports,body) ← edges img e.dir (ts.length+1) ts
  return ⟨e,true,fileOnly,imports,body⟩

def packageAt (img : Image) (dir : String) : Option (List Header) := do
  let entries := listing img dir
  guard (!entries.isEmpty)
  entries.mapM (inspect img)

def outgoing (h : Header) := if h.active then h.imports.map Edge.dir else []

def graph (img : Image) (dir : String) :=
  (packageAt img dir).map (List.flatMap outgoing)

theorem inactive {h : Header} (off : h.active = false) : outgoing h = [] := by
  simp [outgoing,off]

theorem member {img dir hs h} (ok : packageAt img dir = some hs) :
    h ∈ hs ↔ ∃ e ∈ files img, e.dir = dir ∧ sourceName e.name = true ∧ inspect img e = some h := by
  simp only [packageAt,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  simp [ThorFrontPackage.image ok h,listed,and_assoc]

theorem imported {img dir hs child} (ok : packageAt img dir = some hs) :
    (∃ ds, graph img dir = some ds ∧ child ∈ ds) ↔
    ∃ h ∈ hs, h.active = true ∧ ∃ e ∈ h.imports, e.dir = child := by
  simp [graph,ok,List.mem_flatMap]
  apply exists_congr
  intro h
  by_cases on : h.active = true <;> simp [outgoing,on]

end ThorFrontDiscovery
