import ThorSemanticSites

/- Infer a storage-free integer chain from the active packet. The only
   incoming reference is to a by-value built-in int parameter. Each use
   must resolve to the preceding slot. Never infer scalar storage from an
   identifier spelling, a result annotation or the absence of calls. -/
namespace ThorSemanticArithmetic
open ThorSemanticSites
open ThorFrontResolve (edge ids)

abbrev Slot := Nat × Nat

structure Line where
  decl : Nat
  binder : Nat
  value : Nat
  left : Nat
  right : Nat
  deriving Repr, DecidableEq

def useOf (f : File) (i : Nat) (prev : Slot) :=
  kind f i == "Ident" && target f i == some prev && bytesAt f i == bytesAt f prev.2

def binding (f : File) (prev : Slot) (i : Nat) : Option Line := do
  guard (kind f i == "Declaration" && locked f i && (edge f.l i "type").isNone)
  let [x] := ids f.l i | none
  guard (kind f x == "Ident" && name f x != "_" && !scopedOwner f x &&
         (group f i "attributes").getD [] == [])
  let [v] ← group f i "values" | none
  guard (kind f v == "Binary" && ["+", "-", "*"].contains (op f v))
  let a ← edge f.l v "left"
  let b ← edge f.l v "right"
  guard (kind f a == "Literal" && op f a == "integer" && useOf f b prev)
  return ⟨i,x,v,a,b⟩

def chain (f : File) (prev : Slot) : List Nat → Option (List Line × Nat)
  | [] => none
  | [last] => do
      guard (kind f last == "Return")
      let [x] ← group f last "values" | none
      guard (useOf f x prev)
      return ([],last)
  | i::j::rest => do
      let row ← binding f prev i
      let (tail,last) ← chain f (row.decl,row.binder) (j::rest)
      return (row::tail,last)

-- A successful projection includes the final read and all preceding uses.
def follows (f : File) (last : Nat) (prev : Slot) : List Line → Prop
  | [] => ∃ x, kind f last = "Return" ∧ group f last "values" = some [x] ∧
      useOf f x prev = true
  | row::rest => binding f prev row.decl = some row ∧
      follows f last (row.decl,row.binder) rest

theorem connected {f prev stmts rows last} (ok : chain f prev stmts = some (rows,last)) :
    follows f last prev rows := by
  induction stmts generalizing prev rows with
  | nil => simp [chain] at ok
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp [chain,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨k,a,g,done⟩ := ok
      split at done
      next x eq =>
        simp [Option.bind_eq_some_iff] at done
        grind [follows]
      · contradiction
    | cons j tail =>
      simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨row,h,⟨rs,z⟩,hs,eq⟩ := ok
      cases eq
      have same : row.decl = i := by
        simp [binding,guard,Option.bind_eq_some_iff] at h
        obtain ⟨_,go⟩ := h
        split at go
        · simp [Option.bind_eq_some_iff] at go
          obtain ⟨_,_,go⟩ := go
          split at go
          · simp [Option.bind_eq_some_iff] at go
            grind
          · simp at go
        · contradiction
      exact ⟨by rw [same]; exact h, ih hs⟩

structure Plan where
  procId : Nat
  param : Nat
  input : Nat
  result : Nat
  body : Nat
  rows : List Line
  last : Nat
  deriving Repr, DecidableEq

def plan (f : File) (procId : Nat) : Option Plan := do
  guard (kind f procId == "Procedure" && (bytesAt f procId).take 2 == [102,110])
  let sig ← edge f.l procId "type"
  let [field] := children f (← edge f.l sig "params") | none
  let [param] := ids f.l field | none
  let ty ← edge f.l field "type"
  guard (builtin f ty "int" && children f field == [param,ty] && name f param != "_")
  let [out] := children f (← edge f.l sig "results") | none
  let result ← edge f.l out "type"
  guard (builtin f result "int" && children f out == [result])
  let body ← edge f.l procId "body"
  guard (kind f body == "Block")
  let (rows,last) ← chain f (field,param) (children f body)
  return ⟨procId,param,ty,result,body,rows,last⟩
end ThorSemanticArithmetic
