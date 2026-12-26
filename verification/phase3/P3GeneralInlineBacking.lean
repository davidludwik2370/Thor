import P3GeneralInlinePath
import P3GeneralGatherBacking
import P3GeneralPreservedBytes

namespace Production.Standard.General.History.SourcePlace.Inline.Backing
open PartC Control Lifetime Resolved.Core
set_option autoImplicit false

-- A typed consumer needs the form reached by the evaluated selectors.
-- It cannot choose another element type with the same representation size.
def selected : Form → List Selector → Option Form
  | f,[] => some f
  | f,k::ks => (select f k).bind fun p => selected p.child ks

theorem pathType {x y : Location} {xs} (hit : descend x xs = some y) :
    selected x.form xs = some y.form := by
  induction xs generalizing x with
  | nil => cases hit; rfl
  | cons k ks ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨p,part,shape,_⟩ := inside one
    rw [selected,part,Option.bind_some,← shape]
    exact ih rest

def atPath (x : Location) (xs : List Selector) (f : Form)
    (typed : selected x.form xs = some f) : Option (Held f.format.repr) :=
  match hit : descend x xs with
  | none => none
  | some y => some (cast (congrArg (fun a : Form => Held a.format.repr)
      (Option.some.inj ((pathType hit).symm.trans typed))) y.value)

-- A stored reference carries the epoch of its referent at the time it
-- was saved. Index these facts by the location of the pointer word,
-- including the enclosing allocation's generation. The target's *current*
-- owner is deliberately not consulted when a word is read or copied.
structure Stamp where
  ticket : Nat
  authority : Authority

abbrev Stamps := Ref → Option Stamp

def epoch (s : Stamps) (key : Ref) := (s key).map Stamp.ticket

def shift (base : Ref) (i : Nat) := {base with offset := base.offset + i}

-- Recover the inline route to a complete pointer word. A record uses
-- the same padding/default alignment as member selection. A zero-width
-- field or an array of zero-width elements cannot own a pointer word.
mutual
def wordAt : Form → Nat → Option Route
  | .leaf t _,i => if i == 0 && 8 ≤ t.width then some [] else none
  | .fixed n elem,i => do
    let width := elem.format.repr.width
    guard (width != 0 && i / width < n)
    return .item (i / width) :: (← wordAt elem (i % width))
  | .record _ _ fields,i => fieldAt fields 0 i

def fieldAt : List (String × Site × Form) → Nat → Nat → Option Route
  | [],_,_ => none
  | (_,site,f)::more,offset,i => do
    let start := Standard.Calls.align offset f.format.alignment
    let stop := start + f.format.repr.width
    if stop ≤ i then fieldAt more stop i else
      guard (start ≤ i)
      return .field site :: (← wordAt f (i - start))
end

-- Reading via a different alias may add a restriction at the current
-- use. It cannot remove a restriction stored with the pointer word.
-- The outer object can be rebound without making its backing writable.
def effective (f : Form) (s : Stamps) (key : Ref) (raw : Value) (localRule : Authority) : Authority :=
  fun xs => localRule xs <|> (raw.references.findSome? fun (i,_) => do
    let route ← wordAt f i
    guard (route <+: xs)
    let info ← s (shift key i)
    info.authority.copy (xs.drop route.length))

def retain (f : Form) (src : Gather.Element f.format.repr) (i : Nat) : Option Stamp := do
  let ticket ← src.epoch i
  let path ← wordAt f i
  return ⟨ticket,(src.stored.authority.below path).copy⟩

-- Even a partial overwrite destroys the stamp of an overlapping word.
def overwrite (f : Form) (before : Stamps) (dst : Ref) (src : Gather.Element f.format.repr) : Stamps := fun key =>
  let t := f.format.repr
  let i := key.offset - dst.offset
  if Production.origin key != Production.origin dst || t.width == 0 ||
      key.offset + 8 ≤ dst.offset || dst.offset + t.width ≤ key.offset then before key
  else if dst.offset ≤ key.offset && i + 8 ≤ t.width &&
      src.stored.contents.raw.references.any (·.1 == i) then retain f src i
  else none

-- The preserved prefix of an allocation moves with its pointer words.
-- The words point at the same objects even when one points into the
-- old block itself. Newly allocated bytes have no saved references.
def moved (before : Stamps) (old fresh : Window) : Stamps := fun key =>
  if Production.origin key == Production.origin fresh.base then
    let i := key.offset - fresh.base.offset
    if fresh.base.offset ≤ key.offset && i + 8 ≤ min old.size fresh.size then
      before (shift old.base i)
    else none
  else before key

-- Load an element from its typed source place. A copied value can also
-- come directly from an iterator or comprehension via Gather.Element.
def load (f : Form) (h : Heap) (s : Stamps) (x : Held f.format.repr) :
    Option (Gather.Element f.format.repr) := do
  let t := f.format.repr
  let a := route x
  guard (h.shared.owners.lookup (Production.origin a.allocation.base) = a.epoch)
  let (v,i) ← readable h a.allocation 0 t.width
  let raw := bytesAt 8 v i t.width t.name
  if size : raw.bits.length = t.width then
    return ⟨⟨⟨raw,rfl,size⟩,effective f s a.allocation.base raw (x.place.authority.below a.path)⟩,
      fun j => epoch s (shift a.allocation.base j)⟩
  else none

-- The load checks the header, never the pointee. A length operation can
-- still use the captured count without reading the elements.
theorem loaded {f : Form} {h s} {x : Held f.format.repr} {e} (ok : load f h s x = some e) :
    (route x).current h ∧
    (∀ i, e.epoch i = epoch s (shift (route x).allocation.base i)) ∧
    e.stored.authority = effective f s (route x).allocation.base e.stored.contents.raw
      (x.place.authority.below (route x).path) := by
  unfold load at ok
  obtain ⟨_,alive,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨v,i⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨by simpa [guard,failure,AccessPath.current] using alive,fun _ => rfl,rfl⟩
  · contradiction

theorem preserved (s : Stamps) (old fresh : Window) {i : Nat}
    (fits : i + 8 ≤ min old.size fresh.size) :
    moved s old fresh (shift fresh.base i) = s (shift old.base i) := by
  simp [moved,shift,Production.origin,fits]

-- Couple the reference update to the same physical write as Flow.perform.
-- The stamp lives in the slot, not on the alias used for the store.
def store (f : Form) (h : Heap) (s : Stamps) (dst : Held f.format.repr) (src : Gather.Element f.format.repr) :
    Option (Heap × Stamps) := do
  let a := route dst
  guard (h.shared.owners.lookup (Production.origin a.allocation.base) = a.epoch)
  guard (src.stored.contents.raw.references.all fun (i,_) => (retain f src i).isSome)
  let next ← writeWindow 8 h a.allocation 0 src.stored.contents.raw
  return (next,overwrite f s a.allocation.base src)

theorem written {f : Form} {h s} {dst : Held f.format.repr} {src next updates}
    (ok : store f h s dst src = some (next,updates)) :
    writeWindow 8 h (route dst).allocation 0 src.stored.contents.raw = some next ∧
    (route dst).current h ∧ updates = overwrite f s (route dst).allocation.base src := by
  obtain ⟨_,alive,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨k,actual,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨actual,by simpa [guard,failure,AccessPath.current] using alive,rfl⟩

theorem wordWritten (f : Form) (s : Stamps) (dst : Ref) (src : Gather.Element f.format.repr) {i r}
    (within : i + 8 ≤ f.format.repr.width) (present : (i,r) ∈ src.stored.contents.raw.references) :
    overwrite f s dst src (shift dst i) = retain f src i := by
  have included : src.stored.contents.raw.references.any (·.1 == i) = true :=
    List.any_eq_true.mpr ⟨(i,r),present,by simp⟩
  have ne : f.format.repr.width ≠ 0 := by omega
  have overlaps : ¬ dst.offset + i + 8 ≤ dst.offset := by omega
  have inside : ¬f.format.repr.width ≤ i := by omega
  simp [overwrite,shift,Production.origin,ne,overlaps,inside,within,included]

-- A reserve that fits is the identity. Only a successful allocation
-- replacement changes the backing generation. Do not move or reissue
-- the ticket of an independently allocated object referenced inside it.
def reserve (h : Heap) (s : Stamps) (old : Window) (bytes slot ticket : Nat) :
    Option (Window × Heap × Stamps) := do
  if bytes ≤ old.size then return (old,h,s)
  guard (Flow.endable h old)
  let v ← h.shared.objects.lookup old.base
  let (fresh,k) := replaceBlock h old.base slot ticket (Space.extend v bytes)
  return (fresh,k,moved s old fresh)

theorem noMove (h s) (old : Window) (bytes slot ticket) (fits : bytes ≤ old.size) :
    reserve h s old bytes slot ticket = some (old,h,s) := by simp [reserve,fits]

theorem grew {h s} {old : Window} {bytes slot ticket fresh k updates}
    (good : Fresh h) (larger : old.size < bytes)
    (done : reserve h s old bytes slot ticket = some (fresh,k,updates)) :
    (∀ r, sameAllocation old.base r → ¬live k.shared r) ∧
    (∀ i, i + 8 ≤ old.size → updates (shift fresh.base i) = s (shift old.base i)) ∧
    ∃ v, h.shared.objects.lookup old.base = some v ∧
      k.shared.objects.lookup fresh.base = some (Space.extend v bytes) ∧
      Space.Preserved v (Space.extend v bytes) old.size := by
  unfold reserve at done
  rw [ite_eq_right (Nat.not_le.mpr larger)] at done
  obtain ⟨_,permitted,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨v,stored,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  have ready : Authority.CanEnd h old := by
    simpa [guard,failure,Flow.endableIff] using permitted
  obtain ⟨actual,read,size⟩ := ready.1.2.2.2
  rw [stored] at read
  cases read
  have here : live h.shared old.base := by
    obtain ⟨l,tail,eq,_⟩ := List.lookup_eq_some_iff.mp stored
    exact ⟨(old.base,v),by rw [eq]; simp,rfl,rfl⟩
  refine ⟨fun _ same => revokeAllViews good here same _ _ _,?_,
    v,stored,?_,size.symm ▸ Space.grown v bytes⟩
  · intro i fits
    apply preserved
    change i+8 ≤ min old.size (Space.extend v bytes).bits.length
    rw [Space.extent (by omega)]
    omega
  · simp

-- On the 64-bit profile, offsets and counts come from the exact
-- descriptor. A pointer has a single referent. A slice or dynamic array
-- exposes only its visible elements, including when the stride is zero.
inductive Kind where
  | pointer | slice | dynamic
  deriving DecidableEq

def header (kind : Kind) (elem : Form) : Representation Ground :=
  let t := elem.format.repr.source
  match kind with
  | .pointer => ⟨.pointer false t,"pointer",8⟩
  | .slice => ⟨.slice t,"slice-header",16⟩
  | .dynamic => ⟨.dynamic t,"dynamic-header",40⟩

def referent (kind : Kind) (elem : Form) (n : Nat) : Form :=
  match kind with
  | .pointer => elem
  | _ => .fixed n elem

-- Capture an already evaluated, non-nil reference. Its type fixes the
-- stride and its source fixes the permission, address and epoch. Saving
-- the value deliberately does not require a read of the pointee.
def save (kind : Kind) (elem : Form) (count cap : Nat)
    (x : Held (referent kind elem cap).format.repr) :
    Option (Gather.Element (header kind elem)) := do
  let a := route x
  guard (count ≤ cap && cap < 2^63 && cap * elem.format.repr.width < 2^63)
  let conforms : Bool := match kind with
    | .pointer => count == 1 && cap == 1
    | .slice => count == cap
    | .dynamic => a.allocation.base.offset == 0
  guard conforms
  let bits := match kind with
    | .pointer => List.replicate 8 0
    | .slice => List.replicate 8 0 ++ Grow.word count
    | .dynamic => List.replicate 8 0 ++ Grow.word count ++ Grow.word cap ++ List.replicate 16 0
  let auth : Authority := fun path => match path with
    | .backing :: more =>
      if a.allocation.mutable then x.place.authority (a.path ++ more)
      else some a.localSlot.declared.1
    | _ => none
  if width : bits.length = (header kind elem).width then
    return ⟨⟨⟨⟨(header kind elem).name,bits,[(0,a.allocation.base)]⟩,rfl,width⟩,auth⟩,
      fun i => if i == 0 then a.epoch else none⟩
  else none

theorem saved {kind elem count cap x e} (ok : save kind elem count cap x = some e) :
    e.epoch 0 = (route x).epoch ∧
    e.stored.contents.raw.references = [(0,(route x).allocation.base)] ∧
    (e.stored.authority [.backing] = none → (route x).allocation.mutable) := by
  unfold save at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases kind <;> split at ok <;> try contradiction
  all_goals
    cases ok
    refine ⟨rfl,rfl,?_⟩
    dsimp only
    split
    · exact fun _ => by assumption
    · intro bad; contradiction

-- Distinguish nil from an empty but backed slice. Neither a header
-- with a cleanup right nor one copied by value can lend that right.
inductive Target where
  | nil
  | place (loc : Location)

def borrow {t} (src : Gather.Element t) (home : Slot) (path : Route)
    (through : List Slot) (shape : Form) (r : Ref) (ticket : Nat) : Location :=
  let suffix := path ++ [.backing]
  let allow : Authority := fun more =>
    src.stored.authority (.backing :: more.drop suffix.length)
  let w : Window := ⟨r,shape.format.repr.width,true,none⟩
  ⟨shape,⟨⟨home,suffix,⟨w,rfl⟩,allow⟩,ticket,through⟩⟩

def follow (kind : Kind) (elem : Form) (src : Gather.Element (header kind elem))
    (home : Slot) (path : Route) (through : List Slot) : Option Target := do
  let raw := src.stored.contents.raw
  let count := if kind == .pointer then 1 else Grow.extent raw 8
  let cap := if kind == .dynamic then Grow.extent raw 16 else count
  guard (count ≤ cap && cap < 2^63 && cap * elem.format.repr.width < 2^63)
  match raw.references with
  | [] =>
    guard ((kind == .pointer || cap == 0) && src.epoch 0 == none &&
      raw.bits.take 8 == List.replicate 8 0)
    return .nil
  | [(0,r)] =>
    guard ((kind != .dynamic || r.offset == 0) &&
      ((if kind == .slice then Rights.strip raw else raw).bits.take 8 == List.replicate 8 0))
    let ticket ← src.epoch 0
    return .place (borrow src home path through (referent kind elem count) r ticket)
  | _ => none

def cross (h : Heap) (s : Stamps) (kind : Kind) (elem : Form)
    (x : Held (header kind elem)) : Option Target := do
  let e ← load (.leaf (header kind elem) 8) h s x
  follow kind elem e (route x).localSlot (route x).path (route x).lineage

theorem followsWord {kind elem} {src : Gather.Element (header kind elem)} {home path via y}
    (ok : follow kind elem src home path via = some (.place y)) :
    src.stored.contents.raw.references = [(0,y.origin.allocation.base)] ∧
    y.origin.epoch = src.epoch 0 ∧ y.origin.allocation.owner = none ∧
    y.origin.path = path ++ [.backing] ∧
    (y.origin.allocation.mutable ↔ src.stored.authority [.backing] = none) := by
  unfold follow at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
  · rename_i r atWord
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ticket,stamp,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
    exact ⟨atWord,stamp.symm,rfl,rfl,by
      simp [Location.origin,route,borrow,Located.capture,Authority.restrict]⟩
  · contradiction

-- After crossing, any further sequence of ordinary selections and a
-- returned address are tied to the saved reference, not to the cell
-- from which it was loaded. No other heap lookup can renew this epoch.
theorem capturedAt {h s kind elem} {x : Held (header kind elem)} {root y z : Location} {dst}
    (got : cross h s kind elem x = some (.place root))
    (path : Reach root y) (took : y.address dst = some z) :
    (route x).current h ∧
    x.place.authority ((route x).path ++ [.backing]) = none ∧
    (∀ info, s (route x).allocation.base = some info → info.authority [.backing] = none) ∧
    (∀ k, z.origin.current k ↔
      k.shared.owners.lookup (Production.origin root.origin.allocation.base) =
        epoch s (route x).allocation.base) ∧
    (∀ k, ¬z.origin.release k) := by
  obtain ⟨src,read,examined⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨alive,stamp,allow⟩ := loaded read
  obtain ⟨refs,ticket,_,_,write⟩ := followsWord examined
  obtain ⟨canWrite,current,noRelease⟩ := permitsAddress path took
  have passed := write.mp canWrite
  rw [allow] at passed
  have width : 8 ≤ (header kind elem).width := by cases kind <;> simp [header]
  simp [effective,refs,wordAt,width,Authority.below,Authority.copy,shift] at passed
  refine ⟨alive,passed.1,?_,?_,noRelease⟩
  · intro info present
    exact passed.2 () rfl info present
  intro k
  rw [current,AccessPath.current,ticket,stamp]
  exact Iff.rfl

-- A different alias may designate the same slot at the same address.
-- A successful mutable borrow through it still requires that the
-- original reference was writable when it was saved.
theorem throughAlias {kind elem count cap source image h s dst next updates}
    {alias : Held (header kind elem)} {root y z : Location} {atName}
    (made : save kind elem count cap source = some image)
    (put : store (.leaf (header kind elem) 8) h s dst image = some (next,updates))
    (same : (route alias).allocation.base = (route dst).allocation.base)
    (read : cross next updates kind elem alias = some (.place root))
    (path : Reach root y) (took : y.address atName = some z) :
    (route source).allocation.mutable := by
  obtain ⟨stamp,refs,wr⟩ := saved made
  obtain ⟨_,_,update⟩ := written put
  obtain ⟨_,_,allows,_⟩ := capturedAt read path took
  have width : 0 + 8 ≤ (Form.leaf (header kind elem) 8).format.repr.width := by
    cases kind <;> simp [Form.format,header]
  have atWord := wordWritten (.leaf (header kind elem) 8) s (route dst).allocation.base
    image (r := (route source).allocation.base) width (by rw [refs]; simp)
  have retained : retain (.leaf (header kind elem) 8) image 0 =
      some ⟨source.ticket,(image.stored.authority.below []).copy⟩ := by
    have bytes : 8 ≤ (header kind elem).width := width
    simp [retain,stamp,wordAt,bytes,route]
  rw [same,update] at allows
  apply wr
  simpa [Authority.below,Authority.copy] using allows _ (atWord.trans retained)

-- A copy clears restrictions on rebinding the local header, never on
-- accessing shared elements, even through another header inside a row.
theorem copied {kind elem} {src : Gather.Element (header kind elem)} {home path via y}
    (ok : follow kind elem src.copy home path via = some (.place y)) :
    y.origin.epoch = src.epoch 0 ∧
    (y.origin.allocation.mutable ↔ src.stored.authority [.backing] = none) := by
  obtain ⟨_,stamp,_,_,wr⟩ := followsWord ok
  refine ⟨stamp,?_⟩
  simpa [Gather.Element.copy,Authority.copy] using wr

end Production.Standard.General.History.SourcePlace.Inline.Backing
