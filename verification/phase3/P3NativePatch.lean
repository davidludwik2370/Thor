import P3Child

/- Project::run_backend can insert a dummy statement or turn a do body
   into a block. It cannot replace arbitrary generated text. Match the
   diagnostic against a local in the original program before editing.
   Input facts still require frontend and source-map correspondence. -/
namespace Production.Delivery.Child
open PartC
open ThorInput (Bytes)
open ThorFrontResolve (spelling)
set_option autoImplicit false

structure Block where
  token : Nat
  first : Nat
  last : Nat
  deriving DecidableEq

-- Project-relative identity is already resolved here, including
-- case-only aliases that denote the same physical file.
structure Local where
  file : String
  name : String
  start : Nat
  stop : Nat
  original : Site
  explicitVet : Bool
  localProcedure : Bool
  wrap : Option Block
  deriving DecidableEq

def unused (r : Row) (l : Local) :=
  r.kind == "error" && r.file.isSome && r.offset == some l.start &&
  r.messages.head? == some ("'" ++ l.name ++ "' declared but not used")

def eligible (b : Bundle) (l : Local) :=
  !l.explicitVet && l.localProcedure && !l.name.isEmpty &&
  ((b.files.lookup l.file).any fun bytes =>
    decide (l.start < l.stop ∧ l.stop ≤ bytes.length)) &&
  ((b.origins.lookup (l.file,l.start,l.start+1)).any fun source =>
    source.1 == l.original.1 && source.2.1 == l.original.2.1)

-- Local facts are looked up by physical file spelling in the packet,
-- not merely by base name or identifier text.
abbrev Index := String → Nat → String → Option Local

def candidate (b : Bundle) (index : Index) (r : Row) : Option Local := do
  let l ← index (← r.file) (← r.offset) (r.messages.head?.getD "")
  guard (unused r l && eligible b l)
  return l

inductive Change where
  | dummy (pos : Nat)
  | removeDo (pos : Nat)
  | opening (pos : Nat)
  | closing (pos : Nat)
  deriving DecidableEq

def Change.pos : Change → Nat
  | .dummy p | .removeDo p | .opening p | .closing p => p

def Change.drop : Change → Nat
  | .removeDo _ => 2
  | _ => 0

def Change.bytes : Change → Bytes
  | .dummy _ => spelling "\n_ = 0\n"
  | .removeDo _ => []
  | .opening _ => spelling "{\n"
  | .closing _ => spelling "\n}"

structure Patch where
  file : String
  change : Change
  origin : Site
  deriving DecidableEq

def changes (l : Local) : List Patch :=
  ⟨l.file,.dummy l.stop,l.original⟩ ::
    match l.wrap with
    | none => []
    | some w => [⟨l.file,.removeDo w.token,l.original⟩,
      ⟨l.file,.opening w.first,l.original⟩,⟨l.file,.closing w.last,l.original⟩]

-- Only the first diagnostic for a declaration or a block contributes
-- the insertion at that location. Equal point edits keep input order.
def append (ps : List Patch) (p : Patch) :=
  let seen := ps.any fun old => old.file == p.file && match p.change with
    | .dummy n => old.change.pos == n
    | _ => old.change == p.change
  if seen then ps else ps ++ [p]

def insertOrdered (a : Patch) : List Patch → List Patch
  | [] => [a]
  | b::tail =>
    if a.change.pos < b.change.pos || (a.change.pos == b.change.pos && a.change.drop ≤ b.change.drop)
    then a::b::tail else b::insertOrdered a tail

def patches (ls : List Local) :=
  ((ls.flatMap changes).foldl append []).foldr insertOrdered []

def boundary (bs : Bytes) (n : Nat) : Bool :=
  decide (n ≤ bs.length) && bs[n]?.all (fun v => v < 128 || 192 ≤ v)

def rewrite (bs : Bytes) : Nat → List Patch → Option Bytes
  | n,[] => some (bs.drop n)
  | n,p::rest => do
    let i := p.change.pos
    let j := i + p.change.drop
    guard (n ≤ i && boundary bs i && boundary bs j)
    if p.change.drop != 0 then guard ((bs.drop i).take 2 == spelling "do")
    let tail ← rewrite bs j rest
    return (bs.drop n).take (i-n) ++ p.change.bytes ++ tail

def fixFiles (b : Bundle) (ps : List Patch) : Option Tree :=
  b.files.mapM fun (file,bs) => do
    let corrected ← rewrite bs 0 (ps.filter fun p => p.file == file)
    return (file,corrected)

theorem names {b ps files} (good : fixFiles b ps = some files) :
    files.map Prod.fst = b.files.map Prod.fst := by
  unfold fixFiles at good
  generalize b.files = fs at *
  induction fs generalizing files with
  | nil => simp at good; simp [← good]
  | cons f fs ih =>
    obtain ⟨name,contents⟩ := f
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at good
    obtain ⟨_,⟨_,ok⟩,_,rest,eq⟩ := good
    obtain ⟨_,rfl⟩ := ok
    subst_vars
    exact congrArg (List.cons name) (ih rest)

end Production.Delivery.Child
