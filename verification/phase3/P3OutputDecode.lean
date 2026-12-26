import P3OutputJson

/- Rust compiler_output::decode scans for embedded Odin objects in a
   potentially non-UTF8 byte stream. An ASCII opening brace cannot occur
   inside a multi-byte scalar. The cursor only jumps past accepted objects. -/
namespace Production.Delivery.Child.Output
open ThorInput (Bytes)
set_option autoImplicit false

structure Scan where
  found : Bool := false
  errors : List Json := []
  reversed : Tape := []

def collect : Nat → Tape → Scan → Scan
  | 0,_,s | _+1,[],s => s
  | n+1,c::rest,s =>
    match (if c == 123 then packet rest else none) with
    | some (items,left) =>
      collect n left { s with found := true, errors := s.errors ++ items }
    | none => collect n rest {s with reversed := c :: s.reversed}

def report (errors : List Json) (info : Option String) : Json :=
  .object (("errors",.array errors) :: match info with
    | some text => [("information",.str text)]
    | none => [])

def synthetic (successful : Bool) (message : String) :=
  report [.object [("type",.str (if successful then "warning" else "error")),
    ("stage",.str "toolchain"),("pos",.null),("msgs",.array [.str message])]] none

def finish (s : Scan) (successful reporting : Bool) : Json :=
  let info := lossy s.reversed.reverse
  let msg := trimmed info
  if s.found || successful && reporting then
    if !successful && s.errors.isEmpty && !msg.isEmpty then synthetic false msg
    else report s.errors (some info)
  else synthetic successful msg

def decode (raw : Bytes) (successful reporting : Bool) : Json :=
  if raw.isEmpty then report [] none
  else
    let input := codes raw
    match full input with
    | some doc => doc
    | none => finish (collect input.length input {}) successful reporting

theorem complete {raw : Bytes} {j : Json} (ok : full (codes raw) = some j)
    (success reporting : Bool) : decode raw success reporting = j := by
  cases raw with
  | nil => contradiction
  | cons => simp [decode,ok]

theorem empty (success reporting : Bool) : rows (decode [] success reporting) = [] := by
  rfl

theorem mixed {s : Scan} (hit : s.found) (keep : s.errors ≠ [])
    (successful reporting : Bool) :
    rows (finish s successful reporting) = s.errors.map project ∧
      ((finish s successful reporting).field "information").text =
        some (lossy s.reversed.reverse) := by
  cases h : s.errors with
  | nil => contradiction
  | cons => simp only [finish,hit,h,Bool.true_or,List.isEmpty_cons,Bool.and_false,
                        Bool.false_and,ite_true,Bool.false_eq_true,ite_false]
            exact ⟨rfl,rfl⟩

theorem locatedItem (doc : Json) :
    (rows doc).any Row.located ↔ ∃ j ∈ doc.items.getD [],
      (j.field "type").text = some "error" ∧ ((j.field "pos").field "file").text.isSome := by
  simp [rows,List.any_eq_true,located]

theorem headMessage (doc : Json) :
    (project doc).messages.head? =
      ((doc.field "msgs").list.getD []).head?.map (fun v => v.text.getD "") := by
  simp [project]

end Production.Delivery.Child.Output
