import ThorScalarDelivery
import ThorStructured

/- Read the complete file generated for a scalar procedure on the shared
   path. The two validation calls are compile-time tests of the built-in
   int, at depth and mode zero. There is no scratch frame in this shape.
   Never accept a projection obtained just by deleting generated lines. -/
namespace ThorSharedOutput
open ThorScalar ThorScalarDelivery ThorBoundary
set_option maxRecDepth 8192

-- Source::new appends "x_" to the whole private prefix on a
-- collision, equivalently "_x" to the part between the underscores.
def suffixOK : Bytes → Bool
  | [] => true
  | a::b::xs => a == 95 && b == 120 && suffixOK xs
  | _ => false

def initial (salt : Bytes) :=
  salt.length == 12 && salt.all fun b => digit b || (97 ≤ b && b ≤ 102)

def validSalt (salt : Bytes) := initial (salt.take 12) && suffixOK (salt.drop 12)
def pre (salt : Bytes) := ascii "__thor_" ++ salt ++ [95]
def trailer (salt : Bytes) :=
  (ThorStructured.trailer ((pre salt).map UInt8.toNat) {} true).map Nat.toUInt8

def shadowed (f : File) :=
  (f.param :: f.symbol :: f.steps.map Step.localName).contains (ascii "type_of")

def guards (salt : Bytes) (lib qual : Bool) (param : Bytes) :=
  let p := pre salt
  let call := p ++ ascii "pure_validate_4f53cda18c2baa0c("
  let query := (if qual then p ++ ascii "builtin." else []) ++ ascii "type_of("
  let site := ascii ",true,false,0,\" [" ++ p ++ ascii "pure_type_site_"
  call ++ query ++ param ++ ascii "),false" ++ site ++
    ascii (if lib then "5_10]\")\n\n" else "3_8]\")\n\n") ++
    call ++ ascii "int,true" ++ site ++
    ascii (if lib then "5_13]\")\n\n" else "3_11]\")\n\n")

def header (lib : Bool) (f : File) :=
  ascii "package " ++ f.pkg ++ afterPackage lib ++ f.symbol ++ introText .odin ++
    f.param ++ ascii ": int) -> int {\n"

def full (salt : Bytes) (lib : Bool) (f : File) :=
  header lib f ++ guards salt lib (shadowed f) f.param ++
    rows .odin lib f.param f.steps ++ trailer salt

-- Determine the header from the actual output, independently of the
-- source parser. This works even if the counts of statements differ.
def names (lib : Bool) (raw : Bytes) : File :=
  let p := raw.drop 8
  let sym := (tailWord p).drop (afterPackage lib).length
  let x := (tailWord sym).drop (introText .odin).length
  ⟨headWord p, headWord sym, headWord x, []⟩

theorem recovered {f lib} (ok : admissible lib f) (rest : Bytes) :
    names lib (header lib f ++ rest) = {f with steps := []} := by
  simp only [admissible,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,hx⟩,_⟩,_⟩,_⟩ := ok
  have pkg : f.pkg.all atom := by
    split at hp
    · exact name_letters hp
    · rw [beq_iff_eq.mp hp]; decide
  have delim : afterPackage lib = 10 :: (afterPackage lib).tail := by cases lib <;> rfl
  have cut {x : Bytes} (good : x.all atom) {q : Bytes} {b : UInt8}
      (de : q = b :: q.tail) (bad : atom b = false) (ys : Bytes) :
      headWord (x ++ (q ++ ys)) = x ∧ (tailWord (x ++ (q ++ ys))).drop q.length = ys := by
    have eq : q ++ ys = b :: (q.tail ++ ys) := by rw [de] <;> rfl
    refine ⟨by rw [eq,split_head good _ _ bad], ?_⟩
    rw [eq,split_tail good _ _ bad,← eq,List.drop_left]
  have d : introText .odin = 32 :: (introText .odin).tail := rfl
  have e : ascii ": int) -> int {\n" = 58 :: (ascii ": int) -> int {\n").tail := rfl
  have p : ascii "package " = [112,97,99,107,97,103,101,32] := rfl
  simp only [names,header,p,List.append_assoc,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero,(cut pkg delim (by decide) _).1,(cut pkg delim (by decide) _).2,
    (cut (name_letters hf) d (by decide) _).1,(cut (name_letters hf) d (by decide) _).2,
    (cut (name_letters hx) e (by decide) _).1]

def inspect (salt : Bytes) (lib qual : Bool) (raw : Bytes) : Option Bytes := do
  let f := names lib raw
  let h := header lib f
  let rest := (raw.drop h.length).drop (guards salt lib qual f.param).length
  let t := h ++ rest.take (rest.length - (trailer salt).length)
  let body ← read .odin lib t
  guard (validSalt salt && shadowed body == qual && full salt lib body == raw)
  return t

theorem exact {salt lib qual raw t} :
    inspect salt lib qual raw = some t ↔
    validSalt salt = true ∧ ∃ f, admissible lib f = true ∧ shadowed f = qual ∧
      full salt lib f = raw ∧ text .odin lib f = t := by
  constructor
  · simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def]
    rintro ⟨f,readOk,g⟩
    obtain ⟨ok,eq⟩ := exact_read.mp readOk
    split at g
    next checks =>
      simp only [Bool.and_eq_true_iff,beq_iff_eq] at checks
      obtain ⟨_,_,q⟩ := g
      cases q
      exact ⟨checks.1.1,f,ok,checks.1.2,checks.2,eq⟩
    · simp at g
  · rintro ⟨valid,f,ok,rfl,rfl,rfl⟩
    have h : names lib (full salt lib f) = {f with steps := []} := by
      unfold full
      rw [List.append_assoc,List.append_assoc,recovered ok]
    have eq : header lib {f with steps := []} = header lib f := rfl
    have readOk : read .odin lib (header lib f ++ rows .odin lib f.param f.steps) = some f :=
      exact_read.mpr ⟨ok,rfl⟩
    simp only [inspect,h,eq]
    have split : (full salt lib f).drop (header lib f).length =
        guards salt lib (shadowed f) f.param ++ (rows .odin lib f.param f.steps ++ trailer salt) := by
      simp only [full,List.append_assoc,List.drop_left]
    rw [split,List.drop_left,List.length_append,Nat.add_sub_cancel,List.take_left,readOk]
    simp [guard,valid]
    rfl

def targetFile (w : Nat) (W : Type) (salt : Bytes) (qual : Bool) : Model w W :=
  let m := target w W
  let get := fun (r : Request) => inspect salt r.object qual
  { valid := fun r raw => ∃ t, get r raw = some t ∧ m.valid r t
    api := fun r raw => (get r raw).bind (m.api r)
    permits := fun r raw i => ∃ t, get r raw = some t ∧ m.permits r t i
    observes := fun r raw i o => ∃ t, get r raw = some t ∧ m.observes r t i o }

theorem preserves {w f salt} (width : 32 ≤ w) (W : Type) (r : Request)
    (valid : validSalt salt) (ok : admissible r.object f) :
    Refines (source w W) (targetFile w W salt (shadowed f)) r
      (text .thor r.object f) (full salt r.object f) := by
  have a := refines width W r ok
  have e := exact.mpr ⟨valid,f,ok,rfl,rfl,rfl⟩
  refine ⟨⟨_,e,a.valid⟩,by simp only [targetFile,e,Option.bind_some,a.interface_eq],
    fun i p => ⟨_,e,a.accepts i p⟩,?_,?_⟩
  · intro i p
    obtain ⟨o,h⟩ := a.progress i p
    exact ⟨o,_,e,h⟩
  · rintro i p o ⟨t,h,obs⟩
    dsimp only at h
    rw [e] at h
    cases h
    exact a.allowed i p o obs
end ThorSharedOutput
