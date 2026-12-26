import ThorInput

/- A disk location is only a hint. Prove exact request separation, even
   for a constant digest and a store that returns a different completed
   record. Bytes are naturals in the shared source model. The bound below
   is the range of the 64-bit length fields, not a parser search limit. -/
namespace ThorIndexCache
open ThorInput

def le : Nat → Nat → Bytes
  | 0,_ => []
  | n+1,k => k % 256 :: le n (k / 256)

theorem width (n k : Nat) : (le n k).length = n := by
  induction n generalizing k <;> simp [le, *]

theorem number {n a b : Nat} (x : a < 256^n) (y : b < 256^n)
    (h : le n a = le n b) : a = b := by
  induction n generalizing a b with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ n ih =>
    simp only [le,List.cons.injEq] at h
    rw [Nat.pow_succ] at x y
    have := ih (a := a / 256) (b := b / 256)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr x)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr y) h.2
    omega

def frame (field rest : Bytes) := le 8 field.length ++ (field ++ rest)

theorem cancel {a b x y : Bytes} (ha : a.length < 256^8) (hb : b.length < 256^8)
    (h : frame a x = frame b y) : a = b ∧ x = y := by
  unfold frame at h
  have len := congrArg (List.take 8) h
  rw [List.take_append_of_le_length (by simp [width]),
      List.take_append_of_le_length (by simp [width]),
      List.take_of_length_le (by simp [width]),
      List.take_of_length_le (by simp [width])] at len
  have eq := number ha hb len
  rw [eq] at h
  have rest := List.append_cancel_left h
  have data := congrArg (List.take a.length) rest
  rw [List.take_left,eq,List.take_left] at data
  subst b
  exact ⟨rfl,List.append_cancel_left rest⟩

structure Request where
  schema : Bytes
  context : Bytes
  source : Bytes
  deriving DecidableEq

def Fits (r : Request) : Prop :=
  r.schema.length < 256^8 ∧ r.context.length < 256^8 ∧ r.source.length < 256^8

def magic := word "thor-syntax-2" ++ [0]

def body (r : Request) (data : Bytes) :=
  magic ++ frame r.schema (frame r.context (frame r.source data))

theorem separate {a b : Request} {x y : Bytes} (ha : Fits a) (hb : Fits b)
    (h : body a x = body b y) : a = b ∧ x = y := by
  obtain ⟨s,rest⟩ := cancel ha.1 hb.1 (List.append_cancel_left h)
  obtain ⟨c,rest⟩ := cancel ha.2.1 hb.2.1 rest
  obtain ⟨src,payload⟩ := cancel ha.2.2 hb.2.2 rest
  exact ⟨by cases a; cases b; simp_all, payload⟩

-- No assumption about injectivity, collision resistance or contents.
structure Digest where
  hash : Bytes → Bytes
  size : ∀ b, (hash b).length = 64

def encode (d : Digest) (r : Request) (data : Bytes) :=
  let content := body r data
  content ++ d.hash content

def strip (p bs : Bytes) : Option Bytes :=
  if bs.take p.length = p then some (bs.drop p.length) else none

theorem stripped {p x y : Bytes} : strip p x = some y ↔ x = p ++ y := by
  constructor
  · unfold strip
    split
    · rename_i eq
      intro h
      exact (List.take_append_drop p.length x).symm.trans
        (by rw [eq,Option.some.inj h])
    · simp
  · rintro rfl
    simp [strip]

def peel (field rest : Bytes) := strip (le 8 field.length) rest |>.bind (strip field)

theorem peeled {a x y : Bytes} : peel a x = some y ↔ x = frame a y := by
  simp only [peel,Option.bind_eq_some_iff,stripped,frame]
  constructor
  · rintro ⟨_,eq,rfl⟩; exact eq
  · intro eq; exact ⟨_,eq,rfl⟩

def inspect (r : Request) (bs : Bytes) := do
  let rest ← strip magic bs
  let rest ← peel r.schema rest
  let rest ← peel r.context rest
  peel r.source rest

theorem inspected {r b x} : inspect r b = some x ↔ b = body r x := by
  simp only [inspect,bind,Option.bind_eq_some_iff,stripped,peeled,body]
  constructor
  · rintro ⟨_,eq,_,next,_,rfl,rfl⟩; rw [next] at eq; exact eq
  · intro eq; exact ⟨_,eq,_,rfl,_,rfl,rfl⟩

def read (d : Digest) (q : Request) (record : Bytes) : Option Bytes := do
  guard (64 ≤ record.length)
  let n := record.length - 64
  let data ← inspect q (record.take n)
  guard (record.drop n == d.hash (record.take n))
  return data

theorem bound (d : Digest) {a b : Request} (ha : Fits a) (hb : Fits b)
    (x y : Bytes) :
    read d a (encode d b x) = some y ↔ a = b ∧ x = y := by
  have size := d.size (body b x)
  have len : (encode d b x).length = (body b x).length + 64 := by
    rw [encode,List.length_append,size]
  have ok : 64 ≤ (encode d b x).length := by omega
  have atEnd : (encode d b x).length - 64 = (body b x).length := by omega
  have round : read d a (encode d b x) = inspect a (body b x) := by
    simp only [read, ok, atEnd,guard,ite_true]
    simp only [encode,List.take_left,List.drop_left,beq_self_eq_true,
      ite_true,bind,pure,Option.bind]
    cases inspect a (body b x) <;> rfl
  rw [round,inspected]
  constructor
  · intro h
    have eq := separate hb ha h
    exact ⟨eq.1.symm,eq.2⟩
  · rintro ⟨rfl,rfl⟩; rfl

-- A publication stores the product of a deterministic computation. The
-- location can be any function of the request, even a constant. Failed
-- writes publish nothing. A bucket eviction can remove any subset.
abbrev Store := List (Nat × Bytes)

inductive Action where
  | publish (r : Request) (completed : Bool)
  | evict (keep : Nat → Bool)

def update (d : Digest) (bucket : Request → Nat) (make : Request → Bytes)
    (a : Action) (c : Store) : Store :=
  match a with
  | .publish r true => (bucket r,encode d r (make r)) :: c
  | .publish _ false => c
  | .evict keep => c.filter fun row => keep row.1

def ValidAction : Action → Prop
  | .publish r _ => Fits r
  | .evict _ => True

def history (d : Digest) (bucket : Request → Nat) (make : Request → Bytes)
    (actions : List Action) := actions.foldr (update d bucket make) []

theorem originated {d bucket make actions} (ok : ∀ a ∈ actions, ValidAction a)
    {row} (found : row ∈ history d bucket make actions) :
    ∃ r, Fits r ∧ row.2 = encode d r (make r) := by
  induction actions with
  | nil => simp [history] at found
  | cons a tail ih =>
    have rest := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    change row ∈ update d bucket make a (history d bucket make tail) at found
    cases a with
    | publish r done =>
      cases done
      · exact rest found
      · rcases List.mem_cons.mp found with h | h
        · subst row
          exact ⟨r,ok (.publish r true) (by simp),rfl⟩
        · exact rest h
    | evict keep => exact rest (List.mem_filter.mp found).1

def probe (d : Digest) (bucket : Request → Nat) (store : Store) (r : Request) :=
  (store.lookup (bucket r)).bind (read d r)

theorem member {c : Store} {k bs} (h : c.lookup k = some bs) : (k,bs) ∈ c := by
  induction c with
  | nil => contradiction
  | cons row tail ih =>
    obtain ⟨i,b⟩ := row
    simp only [List.lookup] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem hit (d : Digest) (bucket : Request → Nat) (make : Request → Bytes)
    {actions} (ok : ∀ a ∈ actions, ValidAction a)
    {r x} (fits : Fits r) (h : probe d bucket (history d bucket make actions) r = some x) :
    x = make r := by
  obtain ⟨bs,located,checked⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,valid,original⟩ := originated ok (member located)
  change bs = _ at original
  rw [original] at checked
  obtain ⟨rfl,eq⟩ := (bound d fits valid _ _).mp checked
  exact eq.symm

-- A failed decode is a miss. A successful one only needs to round-trip
-- the fields consumed by the current lowering.
structure Layer (α : Type) where
  request : Request
  fits : Fits request
  bucket : Request → Nat
  make : Request → Bytes
  decode : Bytes → Option α

def fetch {α} (d : Digest) (l : Layer α) (actions : List Action) :=
  (probe d l.bucket (history d l.bucket l.make actions) l.request).bind l.decode

def Faithful {α} (l : Layer α) (cold : α) :=
  ∀ x, l.decode (l.make l.request) = some x → x = cold

theorem fetched {α} {d l actions} {cold x : α} (ok : ∀ a ∈ actions, ValidAction a)
    (codec : Faithful l cold) (readBack : fetch d l actions = some x) : x = cold := by
  obtain ⟨bytes,h,decoded⟩ := Option.bind_eq_some_iff.mp readBack
  rw [hit d l.bucket l.make ok l.fits h] at decoded
  exact codec x decoded

def load {α} (d : Digest) (enabled normalized : Bool) (arena raw : Layer α)
    (actions : List Action) (cold : α) : α :=
  if enabled then
    let first := if normalized then fetch d arena actions else none
    (first <|> fetch d raw actions).getD cold
  else cold

theorem transparent {α} (d : Digest) (enabled normalized : Bool)
    (arena raw : Layer α) {actions} (ok : ∀ a ∈ actions, ValidAction a)
    (cold : α) (sc : Faithful arena cold) (rc : Faithful raw cold) :
    load d enabled normalized arena raw actions cold = cold := by
  cases enabled
  · rfl
  cases s : fetch d arena actions with
  | none =>
    cases r : fetch d raw actions with
    | none => cases normalized <;> simp [load,s,r]
    | some b =>
      have := fetched ok rc r
      subst b
      cases normalized <;> simp [load,s,r]
  | some a =>
    have := fetched ok sc s
    subst a
    cases normalized
    · cases r : fetch d raw actions with
      | none => simp [load,r]
      | some b => simpa [load,r] using fetched ok rc r
    · simp [load,s]

-- Production syntax
-- Platform byte operations and the checksum are primitives of this model.
def implementation := include_str "../rust/src/parse_record.rs"

def frameCode := r###"// Checked against ThorIndexCache. A filename selects a candidate only.
use crate::digest::sha256;

const MAGIC: &[u8] = b"thor-syntax-2\0";

pub(crate) fn seal(fields: [&[u8]; 3], payload: &[u8]) -> Vec<u8> {
    let mut record = Vec::with_capacity(
        MAGIC.len() + 24 + fields.iter().map(|f| f.len()).sum::<usize>() + payload.len() + 64,
    );
    record.extend_from_slice(MAGIC);
    for field in fields {
        record.extend_from_slice(&(field.len() as u64).to_le_bytes());
        record.extend_from_slice(field);
    }
    record.extend_from_slice(payload);
    let digest = sha256(&record);
    record.extend_from_slice(digest.as_bytes());
    record
}

pub(crate) fn open<'a>(fields: [&[u8]; 3], record: &'a [u8]) -> Option<&'a [u8]> {
    let (body, checksum) = record.split_at_checked(record.len().checked_sub(64)?)?;
    let mut rest = body.strip_prefix(MAGIC)?;
    for field in fields {
        rest = rest.strip_prefix(&(field.len() as u64).to_le_bytes())?;
        rest = rest.strip_prefix(field)?;
    }
    if checksum != sha256(body).as_bytes() {
        return None;
    }
    Some(rest)
}
"###

set_option maxRecDepth 6000 in
theorem installed_codec : implementation = frameCode := by decide +kernel

end ThorIndexCache
