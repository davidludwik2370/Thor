import ThorServices

/- Closed byte productions. Every variable field comes from source bytes.
   The only output hint is a checked private namespace. Match entire files,
   including declaration locations, imports, captures and ownership exits. -/
namespace ThorServiceInput
open ThorInput (Bytes word digit decimal)
open ThorServices (Request source native)
open ThorPackage (File Output Config Hint join)

def header := word "package main\nmain :: proc() {\n"
def bigHead := word "package main\nimport \"thor:big\"\nmain :: proc() {\n    x := "
def fmtHead (x : Bytes) := word "    x := " ++ x ++ word "\n    s := "
def fmtExpr (a b : Bytes) := word "f\"" ++ a ++ word "{x}" ++ b ++ [34]
def collHead (xs : List Bytes) :=
  word "    ns := []int{" ++ List.intercalate [44] xs ++ word "}\n    ys := "
def collExpr (k : Bytes) := word "[x*" ++ k ++ word " for x in ns]"
def fmtEnd := word "\n    defer delete(s)\n}\n"
def collEnd := word "\n    defer delete(ys)\n}\n"

def original : Request → Bytes
  | .format x a b => header ++ fmtHead x ++ fmtExpr a b ++ fmtEnd
  | .collect xs k => header ++ collHead xs ++ collExpr k ++ collEnd
  | .integer ds => bigHead ++ word "Integer(" ++ ds ++ word ")\n    delete(x)\n}\n"

def digits (s : Bytes) :=
  !s.isEmpty && s.all digit && (s.length == 1 || s.head? != some 48)
def small (s : Bytes) := digits s && s.length ≤ 9
def plain (s : Bytes) := !s.isEmpty && s.all fun c =>
  32 ≤ c && c ≤ 126 && ![34,92,123,125].contains c

def parse (src : Bytes) : Option Request := do
  if src.take bigHead.length == bigHead then
    let ds := (src.drop (bigHead.length + 8)).takeWhile digit
    return .integer ds
  let body := src.drop header.length
  if body.take 9 == word "    x := " then
    let x := (body.drop 9).takeWhile digit
    let tail := body.drop ((fmtHead x).length + 2)
    let a := tail.takeWhile (· != 123)
    let b := (tail.drop (a.length + 3)).takeWhile (· != 34)
    return .format x a b
  let xs := List.splitOn 44 (((body.drop (word "    ns := []int{").length).takeWhile (· != 125)))
  let k := (body.drop ((collHead xs).length + 3)).takeWhile digit
  return .collect xs k

def valid : Request → Bool
  | .integer ds => digits ds
  | .format x a b => small x && plain a && plain b
  | .collect xs k => xs.all small && small k

open ThorServices (magnitude)

theorem width (xs : Bytes) (ok : xs.all digit) : magnitude xs < 10^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have rest := ih ok.2
    have d := ok.1
    simp [digit] at d
    have := Nat.mul_le_mul_right (10^xs.length) (show x-48 ≤ 9 by omega)
    rw [magnitude,List.length_cons,Nat.pow_succ]
    omega

theorem fits {xs} (ok : small xs) : magnitude xs ≤ 10^9 := by
  simp only [small,digits,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Nat.le_trans (Nat.le_of_lt (width _ ok.1.1.2)) (Nat.pow_le_pow_right (by decide) ok.2)

def Portable : Request → Prop
  | .integer _ => True
  | .format x _ _ => magnitude x < 2^63
  | .collect xs k => magnitude k < 2^63 ∧ ∀ x ∈ xs,
      magnitude x < 2^63 ∧ magnitude x * magnitude k < 2^63

theorem portable (q : Request) (ok : valid q) : Portable q := by
  cases q with
  | integer => trivial
  | format x a b =>
    simp only [valid,Bool.and_eq_true] at ok
    exact Nat.lt_of_le_of_lt (fits ok.1.1) (by decide)
  | collect xs k =>
    simp only [valid,Bool.and_eq_true,List.all_eq_true] at ok
    have factor := fits ok.2
    refine ⟨Nat.lt_of_le_of_lt factor (by decide),?_⟩
    intro x member
    have value := fits (ok.1 x member)
    exact ⟨Nat.lt_of_le_of_lt value (by decide),
      Nat.lt_of_le_of_lt (Nat.mul_le_mul value factor) (by decide)⟩

def derive (src : Bytes) : Option Request := do
  let q ← parse src
  if valid q && original q == src then some q else none

def formatName (p : Bytes) (start : Nat) (a b : Bytes) :=
  let base := p ++ word "format_" ++ decimal start
  base ++ [95] ++ decimal (start + (fmtExpr a b).length)

def builder (p : Bytes) (start : Nat) (a b : Bytes) : Bytes :=
  let base := p ++ word "format_" ++ decimal start
  let name := formatName p start a b
  let buf := base ++ word "_builder"
  let api := p ++ word "format."
  let write := fun s => [api,word "buffer_write_string(&",buf,word ", \"",s,word "\")\n"].flatten
  [name,word " :: proc \"odin\"(",p,word "capture_0: $",p,word "Capture_0) -> string {\n",
   buf,word ": ",api,word "Buffer = ---\n",api,word "buffer_init(&",buf,word ")\ndefer ",
   api,word "buffer_destroy(&",buf,word ")\n",write a,p,word "owned_value_1 := (",p,word "capture_0^)\n",
   api,word "write_spec(&",buf,word ".builder,",p,word "owned_value_1,grouping=false, width=0, align=.Right, fill=' ', verb='v', precision=-1, plus=false, space=false, zero=false, alternate=false)\n",
   write b,word "return ",api,word "buffer_owned_text(&",buf,word ")\n}\n\n"].flatten

def formatFile (p x a b : Bytes) : Bytes :=
  let head := fmtHead x
  let start := header.length + head.length
  [header,builder p start a b,head,formatName p start a b,word "(&(x))",
   fmtEnd,word "\nimport ",p,word "format \"__thor_runtime:format\"\n"].flatten

def collectionFile (p path : Bytes) (xs : List Bytes) (k : Bytes) : Bytes :=
  let head := collHead xs
  let start := header.length + head.length
  let base := p ++ word "comprehension_" ++ decimal start
  let name := base ++ [95] ++ decimal (start + (collExpr k).length)
  let ty := p ++ word "Result"
  let api := p ++ word "comprehension."
  [header,name,word " :: proc \"odin\"(",p,word "capture_0: $",p,word "Capture_0, $",ty,
   word ": typeid) -> ",ty,word " {\n",base,word ": [dynamic]",p,word "meta.type_elem_type(",ty,
   word ")\nfor x in (",p,word "capture_0^) {\n",api,word "append_one(&",base,word ",x*",k,
   word ",{",path,word ",4,12,\"main\"})\n}\nreturn ",ty,word "(",api,word "finish_slice(&",base,
   word ",{",path,word ",4,11,\"main\"}))\n}\n\n",head,name,word "(&(ns), []type_of(",p,
   word "default_value(",p,word "default_value((type_of(",api,word "first(ns))){})*",k,word ")))",collEnd,
   word "\n@(private=\"file\")\n",p,word "default_value :: proc \"contextless\" (value: $T) -> T { return value }\n\nimport ",
   p,word "meta \"base:intrinsics\"\n\nimport ",p,word "comprehension \"__thor_runtime:comprehension\"\n"].flatten

def render (salt path : Bytes) (q : Request) : Option Bytes := do
  guard (ThorCallInput.hex 12 salt)
  let p := word "__thor_" ++ salt ++ [95]
  match q with
  | .format x a b => return formatFile p x a b
  | .collect xs k => return collectionFile p (← ThorCallInput.quoted path) xs k
  | .integer ds => return [bigHead,p,word "big.literal_integer(\"",ds,word "\")\n    ",
      p,word "big.compiler_delete(&(x))\n}\n\nimport ",p,word "big \"__thor_runtime:big\"\n"].flatten

def accepts (src dst path salt : Bytes) :=
  (derive src).any fun q => render salt path q == some dst

def Bound (src dst path salt : Bytes) : Prop :=
  ∃ q, parse src = some q ∧ original q = src ∧ render salt path q = some dst ∧ Portable q ∧
    ∀ showInt, native showInt q = source showInt q

theorem checked {src dst path salt} (ok : accepts src dst path salt = true) :
    Bound src dst path salt := by
  unfold accepts derive at ok
  cases h : parse src with
  | none => simp [h] at ok
  | some q =>
    by_cases copy : valid q = true ∧ original q = src
    · refine ⟨q,h,copy.2,?_,portable q copy.1,fun f => ThorServices.agrees f q⟩
      simpa [h,copy] using ok
    · simp [h,copy] at ok

def packageCheck (c : Config) (fs : List File) (out : List Output) (hs : List Hint)
    (obs : List (Bytes × Bytes)) : Bool :=
  match fs,out,hs,obs with
  | [f],[o],[h],[] =>
    f.dir.isEmpty && !f.native && f.selected && ThorPackage.classify c f == some (true,0) &&
      f.dst == o.path && accepts f.raw o.raw (join c.root f.src) h
  | _,_,_,_ => false

theorem package_checked {c f o h}
    (ok : packageCheck c [f] [o] [h] [] = true) :
    f.dir = [] ∧ f.native = false ∧ f.selected = true ∧
    ThorPackage.classify c f = some (true,0) ∧ f.dst = o.path ∧ Bound f.raw o.raw (join c.root f.src) h := by
  simp [packageCheck] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,
    checked (src := f.raw) (dst := o.raw) (path := join c.root f.src) (salt := h) (by simpa using ok.2)⟩

end ThorServiceInput
