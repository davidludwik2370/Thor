import ThorIndexArena

/- The common syntax record algebra. A reader runs on a byte stream, without
   access to the input value. Prove an arbitrary suffix and dictionary law
   before composing any fields. Width and depth rejection in the native
   reader turn a hit into a miss. Integers here have no host width limit. -/
namespace ThorSyntaxCodec
open ThorInput
open ThorIndexArena (varint)

abbrev Dict := List String
abbrev Writer (α : Type) := α → Dict → Bytes × Dict
abbrev Reader (α : Type) := Bytes → Dict → Option (α × Bytes × Dict)
abbrev Codec (α : Type) := Writer α × Reader α

def Exact {α} (c : Codec α) :=
  ∀ x d tail, c.2 ((c.1 x d).1 ++ tail) d = some (x,tail,(c.1 x d).2)

def getInt : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest => do
    guard (b < 256)
    if b < 128 then return (b,rest)
    let (n,t) ← getInt rest
    return (b % 128 + 128*n,t)

theorem digits (n : Nat) (tail : Bytes) :
    getInt (varint n ++ tail) = some (n,tail) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [varint]
    split
    · next h => simp [getInt,guard,h,show n < 256 by omega]
    · next h =>
      have r := ih (n/128) (Nat.div_lt_self (by omega) (by decide))
      have a : 128 + n%128 < 256 := by omega
      have b : ¬ 128 + n%128 < 128 := by omega
      simp [getInt,guard,a,b,r]
      omega

def nat : Codec Nat :=
  (fun x d => (varint x,d), fun bs d => (getInt bs).map fun (n,t) => (n,t,d))

theorem natExact : Exact nat := by intro x d t; simp [nat,digits]

def bytes (s : String) : Bytes := s.toUTF8.data.toList.map UInt8.toNat
def utf8 (xs : Bytes) := String.fromUTF8? ⟨(xs.map UInt8.ofNat).toArray⟩

theorem unicode (s : String) : utf8 (bytes s) = some s := by
  simp [bytes,utf8,Function.comp_def,String.fromUTF8?]
  exact s.isValidUTF8

def putText (s : String) (d : Dict) : Bytes × Dict :=
  let id := d.idxOf s
  if id < d.length then (varint (id*2),d)
  else (varint (id*2+1) ++ varint (bytes s).length ++ bytes s,d ++ [s])

def getText (bs : Bytes) (d : Dict) : Option (String × Bytes × Dict) := do
  let (tag,t) ← getInt bs
  if tag % 2 == 0 then return (← d[tag / 2]?,t,d)
  guard (tag/2 == d.length)
  let (len,rest) ← getInt t
  guard (len ≤ rest.length)
  let s ← utf8 (rest.take len)
  return (s,rest.drop len,d ++ [s])

def text : Codec String := (putText,getText)

theorem textExact : Exact text := by
  intro s d t
  by_cases h : d.idxOf s < d.length
  · simp [text,putText,h,getText,digits,List.getElem_idxOf h]
  · have miss : d.idxOf s = d.length := Nat.le_antisymm List.idxOf_le_length (by omega)
    have odd : (d.length*2+1)%2 = 1 := by omega
    have idx : (d.length*2+1)/2 = d.length := by omega
    simp [text,putText,miss,getText,digits,odd,idx,guard,unicode]


def pair {α β} (a : Codec α) (b : Codec β) : Codec (α × β) :=
  (fun (x,y) d =>
      let (s,e) := a.1 x d
      let (t,f) := b.1 y e
      (s ++ t,f),
   fun bs d => do
     let (x,t,e) ← a.2 bs d
     let (y,r,f) ← b.2 t e
     return ((x,y),r,f))

theorem paired {α β} {a : Codec α} {b : Codec β} (ha : Exact a) (hb : Exact b) :
    Exact (pair a b) := by
  unfold Exact at ha hb
  rintro ⟨x,y⟩ d t
  simp [pair,ha,hb]

def emitAll {α} (a : Codec α) : Writer (List α)
  | [],d => ([],d)
  | x::xs,d =>
    let (s,e) := a.1 x d
    let (t,f) := emitAll a xs e
    (s ++ t,f)

def readAll {α} (a : Codec α) : Nat → Reader (List α)
  | 0,bs,d => some ([],bs,d)
  | n+1,bs,d => do
    let (x,t,e) ← a.2 bs d
    let (xs,r,f) ← readAll a n t e
    return (x::xs,r,f)

theorem ordered {α} {a : Codec α} (ha : Exact a) (xs : List α) (d : Dict) (t : Bytes) :
    readAll a xs.length ((emitAll a xs d).1 ++ t) d = some (xs,t,(emitAll a xs d).2) := by
  unfold Exact at ha
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [emitAll,readAll,ha,ih]

def array {α} (a : Codec α) : Codec (List α) :=
  (fun xs d =>
    let (s,e) := emitAll a xs d
    (varint xs.length ++ s,e),
   fun bs d => do
    let (n,t) ← getInt bs
    readAll a n t d)

theorem counted {α} {a : Codec α} (ha : Exact a) : Exact (array a) := by
  intro xs d t
  simp [array,digits,ordered ha]

def convert {α β} (a : Codec α) (toFields : β → α) (restore : α → β) : Codec β :=
  (fun x d => a.1 (toFields x) d,
   fun bs d => (a.2 bs d).map fun (x,t,e) => (restore x,t,e))

theorem converted {α β} {a : Codec α} {f : β → α} {g : α → β} (ha : Exact a)
    (left : ∀ x, g (f x) = x) : Exact (convert a f g) := by
  intro x d t
  unfold Exact at ha
  simp [convert,ha,left]

def optional {α} (a : Codec α) : Codec (Option α) :=
  (fun x d => match x with
    | none => ([0],d)
    | some y => let (s,e) := a.1 y d; (1::s,e),
   fun bs d => match bs with
    | 0::t => some (none,t,d)
    | 1::t => (a.2 t d).map fun (y,r,e) => (some y,r,e)
    | _ => none)

theorem maybe {α} {a : Codec α} (ha : Exact a) : Exact (optional a) := by
  intro x d t
  unfold Exact at ha
  cases x <;> simp [optional,ha]

def signed : Codec Int :=
  convert (pair nat nat) (fun x => (x.toNat,(-x).toNat)) (fun (a,b) => (a : Int) - b)

theorem signedExact : Exact signed := by
  apply converted (paired natExact natExact)
  intro x
  dsimp
  omega

def encode {α} (c : Codec α) (x : α) := (c.1 x []).1
def decode {α} (c : Codec α) (b : Bytes) : Option α := do
  let (x,rest,_) ← c.2 b []
  guard rest.isEmpty
  return x

theorem roundtrip {α} {c : Codec α} (ok : Exact c) (x : α) :
    decode c (encode c x) = some x := by
  have step := ok x [] []
  rw [List.append_nil] at step
  simp [decode,encode,step,guard]

theorem distinct {α} {c : Codec α} (ok : Exact c) {x y : α}
    (same : encode c x = encode c y) : x = y := by
  have h := roundtrip ok x
  rw [same,roundtrip ok] at h
  exact Option.some.inj h.symm

end ThorSyntaxCodec
