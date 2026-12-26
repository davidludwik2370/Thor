import ThorIndexRendering

/- Mathematical storage correspondence. Length is the live extent. Capacity
   bounds the backing region but cannot make a subscript or endpoint valid.
   No operation here gives meaning to invalid unchecked native accesses. -/
namespace ThorIndexStorage
open ThorSemantics ThorIndexExpressions
open ThorIndex (targetRead Valid)
open ThorTranslation (outside widen)

inductive Width where
  | signed (value : Int) (lo : -(2^127) ≤ value) (hi : value < 2^127)
  | unsigned (value : Nat) (hi : value < 2^128)

def integer : Width → Int
  | .signed x .. => x
  | .unsigned x .. => x

/-- Widen before adding, never negate the signed minimum, and never narrow
    an unsigned input to a signed machine integer before checking it. -/
def checked (bits len : Nat) : Width → Option Nat
  | .signed x .. =>
      let y := if x < 0 then Int.ofNat len + x else x
      if outside len y then none else some (y.toNat % 2^bits)
  | .unsigned x .. => if x > len then none else some (x % 2^bits)

theorem machine (bits n : Nat) (fits : n < 2^bits) (len : n < 2^127) (w : Width) :
    let j := offset n (integer w)
    checked bits n w = (if 0 ≤ j ∧ j ≤ n then some j.toNat else none) ∧
    (match w with
     | .signed .. => -(2^127) ≤ j ∧ j < 2^127
     | .unsigned .. => 0 ≤ j ∧ j < 2^128) := by
  cases w with
  | signed x lo hi =>
    refine ⟨?_,ThorTranslation.widened_fits n x len lo hi⟩
    change (if outside n (widen n x) then none else some ((widen n x).toNat % 2^bits)) =
      (if 0 ≤ widen n x ∧ widen n x ≤ n then some (widen n x).toNat else none)
    simp only [outside,decide_eq_true_eq]
    split <;> split
    · omega
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
    · omega
  | unsigned x hi =>
    have nonnegative : ¬((x : Int) < 0) := by omega
    simp only [checked,integer,offset,nonnegative,↓reduceIte]
    refine ⟨?_,by omega⟩
    split <;> split
    · omega
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega)]; rfl
    · omega

structure Region where
  view : View
  capacity : Nat
  within : view.size ≤ capacity

def backed (r : Region) (s : World) :=
  s.heap.alive r.view.header.root = true ∧ r.view.size < 2^63 ∧
  r.view.base + r.capacity ≤ (contents s r.view.header).length

theorem limit {r : Region} {s : World} (ok : backed r s)
    (v : View) (c : Chain r.view v) : Valid v s := by
  obtain ⟨eq,_,lower,upper⟩ := nested _ _ c
  obtain ⟨live,width,room⟩ := ok
  have le := r.within
  unfold Valid contents at *
  rw [eq]
  exact ⟨live,by omega,by omega⟩

theorem range (v : View) (s : World) (l h : Int) :
    (∃ u, project v l h s = (.ok u,s)) ↔
    0 ≤ offset v.size l ∧ offset v.size l ≤ offset v.size h ∧ offset v.size h ≤ v.size := by
  unfold project
  split <;> simp_all [done,stop]

theorem exact_length {v u : View} {l h : Int} {s t : World}
    (ok : project v l h s = (.ok u,t)) :
    u.base = v.base + (offset v.size l).toNat ∧
    u.size = (offset v.size h - offset v.size l).toNat ∧
    u.header = v.header.loan ∧ u.writable = v.writable ∧ t = s := by
  unfold project at ok
  split at ok
  · simp [done] at ok
    rw [← ok.1,← ok.2]; simp
  · simp [stop] at ok

theorem invalidated {root v : View} (c : Chain root v) {s : World}
    (gone : s.heap.alive root.header.root = false) (i : Int) (write : Bool) :
    locate v i write s = (.error .invalid,s) := by
  simp [locate,(nested _ _ c).1,gone]

theorem no_widen {root v : View} (c : Chain root v) {s : World}
    (live : s.heap.alive root.header.root = true) (ro : root.writable = false) (i : Int) :
    locate v i true s = (.error .rejected,s) := by
  obtain ⟨r,p,_⟩ := nested _ _ c
  simp [locate,r,p,live,ro]

theorem access {v : View} {s : World} (ok : Valid v s) (x : Int) :
    targetRead v x s =
      if -(v.size:Int) ≤ x ∧ x < v.size then
        (.ok ((contents s v.header)[v.base+(offset v.size x).toNat]?.getD 0),s)
      else (.error .trap,s) := by
  rw [ThorIndex.element]
  obtain ⟨live,_,fits⟩ := ok
  simp only [ThorIndex.sourceRead,ThorSemantics.bind,locate,live,element_range,ThorEvaluation.loadCell]
  by_cases h : -(v.size:Int) ≤ x ∧ x < v.size
  · have sides := (element_range v.size x).mpr h
    have inRange : v.base + (offset v.size x).toNat < (contents s v.header).length := by omega
    simp [h,inRange]
  · simp [h]

def bytes (text : String) : List Int := text.toUTF8.data.toList.map (fun b => Int.ofNat b.toNat)

theorem byte_read {v : View} {s : World} (text : String) (x : Int)
    (live : s.heap.alive v.header.root = true) (start : v.base = 0)
    (data : contents s v.header = bytes text)
    (size : v.size = text.utf8ByteSize) (fits : v.size < 2^63) :
    targetRead v x s =
      if -(text.utf8ByteSize:Int) ≤ x ∧ x < text.utf8ByteSize then
        (.ok ((bytes text)[(offset text.utf8ByteSize x).toNat]?.getD 0),s)
      else (.error .trap,s) := by
  have valid : Valid v s := ⟨live,fits,by simp [start,data,size,bytes]⟩
  rw [access valid]
  simp [size,start,data]


open ThorIndexDispatch

/-- Native key domains and per-file Odin mode must not enter the signed
    slice helper. The operations on these keys belong to the Odin backend. -/
theorem bypass (c : Context) (arg : Option α)
    (native : c.storage = .map ∨ c.storage = .enumeration ∨ c.storage = .pointer ∨
      c.key = .enumeration ∨ c.migrated = true ∨ c.native = true) :
    choose c arg = none := by
  cases eq : choose c arg with
  | none => rfl
  | some b =>
    obtain ⟨g,_,_,shape,_⟩ := reaches.mp eq
    have skip := g .skip (by simp [order])
    have special := g .special (by simp [order])
    rcases native with e|e|e|e|e|e
    · simp [e] at shape
    · simp [e] at shape
    · simp [e] at shape
    · simp [diverts,needs,e] at skip
    · simp [diverts,needs,e] at skip
    · simp [diverts,e] at special


open ThorEvaluation (Place commit writeList stores)
open ThorIndex (Work after lift)

/-- Address and value expressions may use different local file and statement
    policies. In particular an unchecked enclosing read cannot reclassify
    a checked failure in its key, or run the load after it. -/
theorem key_failure (m : ThorEvaluation.Bounds) (b : Expr View) (i : Expr Int)
    {v : View} {s t u : World} {why : Stop}
    (base : source b s = .value v t) (key : source i t = .abrupt why u) :
    target (.read m b i) s = .abrupt why u ∧
    target (.address m b i) s = .abrupt why u := by
  simp [preserves,source,after,base,key]

theorem early_failure (ps : List Place) (xs : List Int) (qs : List Place) (ys : List Int)
    (s t : World) (e : Stop) (len : ps.length = xs.length)
    (h : stores ps xs s = (.error e,t)) :
    writeList (ps ++ qs) (xs ++ ys) s = (.error e,t) := by
  rw [ThorEvaluation.written]
  induction ps generalizing xs s with
  | nil =>
    cases xs <;> simp [stores,done] at len h
  | cons p ps ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.cons_append,stores,ThorSemantics.seq,ThorSemantics.bind] at h ⊢
      cases hp : commit p x s with
      | mk status next =>
        cases status with
        | error why => simpa [hp] using h
        | ok result =>
          apply ih xs next (by simpa using len)
          simpa [hp] using h

/-- The value phase cannot begin while any address is still outstanding.
    No distinctness condition is imposed on the successful destinations. -/
theorem address_failure (left : List (Expr Place)) (right : List (Expr Int)) (s t : World)
    (e : Stop) (h : gather source left s = .abrupt e t) :
    (saveAll left fun ps => saveAll right fun xs => lift (writeList ps xs)) s = .abrupt e t := by
  rw [writes,assignment,after,h]

end ThorIndexStorage
