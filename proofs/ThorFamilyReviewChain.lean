import ThorSemanticArithmetic

/- Check the scalar projection itself, independently of the family
   grammar. Every statement in the block must be accounted for in
   order. In particular the projection cannot silently omit an owner. -/
namespace ThorFamilyReviewChain
open ThorSemanticArithmetic (Line plan chain binding useOf)
open ThorSemanticSites (File kind locked children group scopedOwner op)
open ThorFrontResolve (edge)
set_option maxRecDepth 8192

def plain (u : File) (r : Line) :=
  kind u r.decl = "Declaration" ∧ locked u r.decl ∧ scopedOwner u r.binder = false ∧
  group u r.decl "values" = some [r.value] ∧ kind u r.value = "Binary" ∧
  (op u r.value = "+" ∨ op u r.value = "-" ∨ op u r.value = "*") ∧
  edge u.l r.value "left" = some r.left ∧ kind u r.left = "Literal" ∧
  op u r.left = "integer" ∧ edge u.l r.value "right" = some r.right ∧ kind u r.right = "Ident"

theorem row {u prev i r} (ok : binding u prev i = some r) :
    r.decl = i ∧ plain u r := by
  simp [binding,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,go⟩ := ok
  split at go
  · simp [Option.bind_eq_some_iff] at go
    obtain ⟨b,_,go⟩ := go
    split at go
    · simp [Option.bind_eq_some_iff,useOf] at go
      obtain ⟨values,bin,_,left,_,right,atom,rfl⟩ := go
      exact ⟨rfl,a.1,a.2.1,b.2.2.1,values,bin.1,(by dsimp; grind),
        left,atom.1,atom.2.1,right,atom.2.2.1⟩
    · simp at go
  · contradiction

theorem order {u prev stmts rows last} (ok : chain u prev stmts = some (rows,last)) :
    stmts = rows.map Line.decl ++ [last] ∧
    kind u last = "Return" ∧ ∀ r ∈ rows, plain u r := by
  induction stmts generalizing prev rows with
  | nil => simp [chain] at ok
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp [chain,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨k,_,_,done⟩ := ok
      split at done
      · simp [Option.bind_eq_some_iff] at done
        grind
      · contradiction
    | cons j tail =>
      simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨r,h,⟨rs,z⟩,hs,eq⟩ := ok
      cases eq
      have ⟨id,first⟩ := row h
      have ⟨tailEq,exit,rest⟩ := ih hs
      refine ⟨by simp [id,← tailEq],exit,?_⟩
      exact List.forall_mem_cons.mpr ⟨first,rest⟩

theorem coverage {u i p} (ok : plan u i = some p) :
    edge u.l i "body" = some p.body ∧
    children u p.body = p.rows.map Line.decl ++ [p.last] ∧ kind u p.last = "Return" ∧
    ∀ r ∈ p.rows, plain u r := by
  simp [plan,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,go⟩ := ok
  split at go
  · split at go
    · simp [Option.bind_eq_some_iff] at go
      obtain ⟨_,_,_,_,_,go⟩ := go
      split at go
      · simp [Option.bind_eq_some_iff] at go
        obtain ⟨_,_,_,_,body,_,_,_,chainOk,rfl⟩ := go
        exact ⟨body,order chainOk⟩
      · contradiction
    · contradiction
  · contradiction

theorem rejectCall {u i b d v} (body : edge u.l i "body" = some b) (stmt : d ∈ children u b)
    (decl : kind u d = "Declaration") (values : group u d "values" = some [v])
    (call : kind u v = "Call") : plan u i = none := by
  cases hit : plan u i with
  | none => rfl
  | some p =>
    obtain ⟨link,cs,exit,rows⟩ := coverage hit
    rw [body] at link
    cases link
    rw [cs,List.mem_append,List.mem_singleton] at stmt
    rcases stmt with h|rfl
    · obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
      have props := rows r m
      unfold plain at props
      grind
    · grind

end ThorFamilyReviewChain
