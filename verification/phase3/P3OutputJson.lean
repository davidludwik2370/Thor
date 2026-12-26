import P3OutputNumber

namespace Production.Delivery.Child.Output
set_option autoImplicit false

inductive Json where
  | null
  | bool (value : Bool)
  | num (n : Numeric)
  | str (text : String)
  | array (values : List Json)
  | object (fields : List (String × Json))

-- Later inserts replace earlier members in serde_json::Value. Keep the
-- tree available to diagnostic mapping until that boundary is fixed.
def Json.field (key : String) : Json → Json
  | .object fields => (fields.reverse.lookup key).getD .null
  | _ => .null

def Json.text : Json → Option String
  | .str s => some s
  | _ => none
def Json.index : Json → Option Nat
  | .num n => n.offset
  | _ => none
def Json.list : Json → Option (List Json)
  | .array xs => some xs
  | _ => none

abbrev Parser (α : Type) := Tape → Option (α × Tape)

-- One element per iteration. After a comma an actual element is
-- required, even for empty arrays or an immediately following close.
def more {α : Type} (close : Nat) (item : Parser α) : Nat → Parser (List α)
  | 0,_ => none
  | n+1,raw => do
    let (x,tail) ← item raw
    let c::after := skip tail | none
    if c == close then return ([x],after)
    guard (c == 44)
    let (xs,rest) ← more close item n (skip after)
    return (x::xs,rest)

def sequence {α : Type} (close : Nat) (item : Parser α) (raw : Tape) :
    Option (List α × Tape) := do
  let head::rest := skip raw | none
  if head == close then return ([],rest)
  more close item raw.length (head::rest)

def pair (value : Parser Json) : Parser (String × Json) := fun raw => do
  let (key,left) ← string raw
  let 58::rest := skip left | none
  let (v,after) ← value (skip rest)
  return ((key,v),after)

def simple : Parser Json
  | 110::117::108::108::rest => some (.null,rest)
  | 116::114::117::101::rest => some (.bool true,rest)
  | 102::97::108::115::101::rest => some (.bool false,rest)
  | 34::xs => (string (34::xs)).map fun (s,left) => (.str s,left)
  | xs => (number xs).map fun (n,left) => (.num n,left)

-- The pinned serde_json reader starts with 128 and refuses a container
-- when decrementing to zero. Scalar children at depth 127 are legal.
def value : Nat → Parser Json
  | 0,xs => simple xs
  | n+1,123::xs => (sequence 125 (pair (value n)) xs).map fun (fs,rest) => (.object fs,rest)
  | n+1,91::xs => (sequence 93 (value n) xs).map fun (vs,rest) => (.array vs,rest)
  | _+1,xs => simple xs

def Json.items (j : Json) := (j.field "errors").list

-- A standalone object permits trailing JSON whitespace only. Scanning
-- mixed progress instead takes exactly one object and resumes at rest.
def full (codes : Tape) : Option Json := do
  let (packet,left) ← value 127 (skip codes)
  guard ((skip left).isEmpty && packet.items.isSome)
  return packet

def packet (tail : Tape) : Option (List Json × Tape) := do
  let (doc,left) ← value 127 (123::tail)
  return (← doc.items,left)

def project (j : Json) : Row :=
  let pos := j.field "pos"
  let messages := ((j.field "msgs").list.getD []).map (fun it => it.text.getD "")
  ⟨(j.field "type").text.getD "", (pos.field "file").text, (pos.field "offset").index, messages⟩

-- Collision recognition iterates over string elements. Unused repair
-- inspects precisely element zero. A non-string in slot zero must not
-- promote a later candidate, and an empty placeholder cannot collide.
def rows (doc : Json) : List Row := (doc.items.getD []).map project

theorem located (j : Json) :
    (project j).located ↔ (j.field "type").text = some "error" ∧
      ((j.field "pos").field "file").text.isSome := by
  simp only [Row.located,project]
  cases (j.field "type").text <;> simp

theorem indexed {j : Json} {k : Nat} (hit : (project j).offset = some k) :
    ∃ n, (j.field "pos").field "offset" = .num n ∧
      n.negative = false ∧ n.fraction = none ∧ n.scale = none ∧
      k = magnitude n.whole ∧ k < 2^64 := by
  simp only [project] at hit
  cases h : (j.field "pos").field "offset" <;> rw [h] at hit <;> try contradiction
  exact ⟨_,rfl,offsetShape.mp hit⟩

end Production.Delivery.Child.Output
